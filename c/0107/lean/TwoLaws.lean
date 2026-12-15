import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite algebra for the two likelihoods in the adaptive retrieval note.
A and B are the all-original and fresh-request masses, e and f their
wrong-output masses relative to the target bit. h and c are the two
pure-path masses and m is the residual. Aggregate over setup, completed table and transcript together, scaling
each conditional mass by the probability of the setup and completion.
Privacy, the path decompositions and entropy are separate informal steps.
-/
noncomputable section
namespace TwoLaws
open Finset

def score (s A B e f : ℝ) : ℝ :=
  ((A - 2*e) + s/3*(B - 2*f)) / (A + s*B)

theorem bounded {s A B e f : ℝ} (hs : 0 < s)
    (he : 0 ≤ e) (heA : e ≤ A) (hf : 0 ≤ f) (hfB : f ≤ B) :
    |score s A B e f| ≤ 1 := by
  have ha : 0 ≤ A := he.trans heA
  have hb : 0 ≤ B := hf.trans hfB
  unfold score
  rcases (show 0 ≤ A+s*B by positivity).eq_or_lt with hz|hz
  · simp [← hz]
  apply abs_le.mpr
  constructor
  · rw [le_div_iff₀ hz]
    nlinarith [mul_le_mul_of_nonneg_left hfB hs.le, mul_nonneg hs.le hb]
  · rw [div_le_iff₀ hz]
    nlinarith [mul_nonneg hs.le hf, mul_nonneg hs.le hb]

theorem point {s A B e f h c m : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (he : 0 ≤ e) (heA : e ≤ A) (hf : 0 ≤ f) (hfB : f ≤ B)
    (hh : 0 ≤ h) (hhA : h ≤ A) (hc : 0 ≤ c) (hcB : c ≤ B) (hm : 0 ≤ m) :
    h + c/3 - m - 2*s/3*B - (2/s)*e - 2/3*f ≤
      (h+c+m)*score s A B e f := by
  have ha := hh.trans hhA
  have hb := hc.trans hcB
  have residual := mul_le_mul_of_nonneg_left (abs_le.mp (bounded hs he heA hf hfB)).1 hm
  suffices h + c/3 - 2*s/3*B - (2/s)*e - 2/3*f ≤
      (h+c)*score s A B e f by linarith
  have sub : s*(h+c) ≤ A+s*B := by
    nlinarith [mul_le_mul_of_nonneg_left hcB hs.le]
  rcases (show 0 ≤ A+s*B by positivity).eq_or_lt with hz|hz
  · have ah : A = 0 := by nlinarith [mul_nonneg hs.le hb]
    have bh : B = 0 := by nlinarith
    have eh : e = 0 := by linarith
    have fh : f = 0 := by linarith
    have ch : c = 0 := by linarith
    have hh0 : h = 0 := by linarith
    simp [ah,bh,eh,fh,ch,hh0]
  have first : (h+c)*(2*e) ≤ (2/s)*e*(A+s*B) := by
    have H := mul_le_mul_of_nonneg_right sub he
    field_simp
    nlinarith
  have second := mul_le_mul_of_nonneg_right sub hf
  have loss : h*(s*B) ≤ (A+s*B)*(s*B) :=
    mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hs.le hb]) (mul_nonneg hs.le hb)
  unfold score
  rw [← mul_div_assoc, le_div_iff₀ hz]
  have ca := mul_nonneg hc ha
  linarith only [first,second,loss,ca]

theorem aggregate {T : Type} [Fintype T]
    (s ε : ℝ) (A B e f h c m : T → ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (he : ∀ t, 0 ≤ e t) (heA : ∀ t, e t ≤ A t)
    (hf : ∀ t, 0 ≤ f t) (hfB : ∀ t, f t ≤ B t)
    (hh : ∀ t, 0 ≤ h t) (hhA : ∀ t, h t ≤ A t)
    (hc : ∀ t, 0 ≤ c t) (hcB : ∀ t, c t ≤ B t) (hm : ∀ t, 0 ≤ m t)
    (unit : ∑ t, (h t + c t + m t) = 1)
    (mass : ∑ t, B t = 1)
    (realErr : ∑ t, e t ≤ ε)
    (freshErr : ∑ t, f t ≤ ε + (∑ t, h t) + ∑ t, m t) :
    1/3 - 2*(∑ t, m t) - 2*s/3 - (2/s + 2/3)*ε ≤
      ∑ t, (h t+c t+m t)*score s (A t) (B t) (e t) (f t) := by
  have key := sum_le_sum (s := (univ : Finset T)) fun t _ =>
    point hs hs1 (he t) (heA t) (hf t) (hfB t)
      (hh t) (hhA t) (hc t) (hcB t) (hm t)
  refine le_trans ?_ key
  simp only [sum_sub_distrib, sum_add_distrib, show (∑ t, c t / 3) = (∑ t, c t) / 3 by simp only [div_eq_mul_inv, sum_mul], ← mul_sum, mass] at unit ⊢
  have ae := mul_le_mul_of_nonneg_left realErr (show 0 ≤ 2/s by positivity)
  linarith only [ae,freshErr,unit]

/-- Clip each label's nonnegative weight to the estimated transcript mass. -/
def clip (u v d : ℝ) : ℝ := (min u d - min v d) / d

theorem clip_bounded {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    |clip u v d| ≤ 1 := by
  unfold clip
  rcases hd.eq_or_lt with h|h
  · simp [← h]
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
  apply abs_le.mpr
  constructor <;> linarith [le_min hu hd, le_min hv hd, min_le_right u d, min_le_right v d]

/-- The denominator cancels even when the quantized mass vanishes. -/
theorem cancel {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    d * clip u v d = min u d - min v d := by
  unfold clip
  rcases hd.eq_or_lt with h|h
  · simp [← h, min_eq_right hu, min_eq_right hv]
  field_simp

/-- r is the reference mass and p the target mass. The correct-output
part g under study is dominated by p and u, the candidate correct mass. -/
theorem transfer {r p d u v g : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hr : d ≤ r) (hp : g ≤ p) (hg : g ≤ u) :
    g - v - 2*(r-d) - |r-p| ≤ r * clip u v d := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (clip_bounded hu hv hd)).1
    (sub_nonneg.mpr hr)
  have hdg : g - (r-d) - |r-p| ≤ min u d :=
    le_min (by linarith [abs_nonneg (r-p)]) (by linarith [neg_le_abs (r-p)])
  linarith only [h,hdg,min_le_left v d,cancel hu hv hd]

/-- Consequences for the four patterns 00, 01, 10 and 11. -/
theorem balance {a b c d D : ℝ}
    (mass : a+b+c+d=1) (empty : a ≤ b+c+d+D)
    (left : b ≤ c+d+D) (right : c ≤ b+d+D) (both : d ≤ D) :
    a ≤ (1+D)/2 ∧ |b-c| ≤ 2*D ∧ 1/4-7*D/4 ≤ min b c := by
  refine ⟨by linarith, abs_le.mpr ?_, le_min ?_ ?_⟩
  · constructor <;> linarith
  · linarith
  · linarith

/-- A one-sided estimate on all events and closeness of total masses
give a two-sided estimate by applying the first to a complement. -/
theorem events {a b c d D : ℝ} (diff : |c-b| ≤ 2*D)
    (pos : a ≤ d+2*D) (neg : c-a ≤ b-d+2*D) (hD : 0 ≤ D) :
    |a-d| ≤ 4*D := by
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp diff).1])

/-- A correct component competes with the mean of the other clipped
labels. The sum of those other labels is bounded by the wrong mass. -/
theorem label_transfer {r p d u v g avg k : ℝ} (hu : 0 ≤ u)
    (hd : 0 ≤ d) (hr : d ≤ r) (hp : g ≤ p) (hg : g ≤ u)
    (ha : 0 ≤ avg) (hk : 0 < k) (hv : k*avg ≤ v) :
    g - v/k - 2*(r-d) - |r-p| ≤ r * clip u avg d := by
  have h := transfer hu ha hd hr hp hg
  linarith [show avg ≤ v/k from (le_div_iff₀ hk).mpr (by linarith)]

/-- A ternary alphabet and at most two addresses. Z is the additive
slack in the four mask inequalities after multiplication by two. -/
theorem ternary {a b c d Z : ℝ}
    (mass : a+b+c+d=1) (empty : 2*a ≤ b+c+d+Z)
    (left : 2*b ≤ c+d+Z) (right : 2*c ≤ b+d+Z) (both : 2*d ≤ Z) :
    4/23 ≤ Z := by linarith

/-- Limiting layer sums for five possible labels and three addresses. -/
theorem five_labels {a b c d : ℝ}
    (mass : a+b+c+d=1)
    (empty : 4*a ≤ b+c+d) (singles : 4*b ≤ 2*b+3*c+3*d)
    (pairs : 4*c ≤ b+2*c+3*d) (full : 4*d ≤ 0) : False := by
  linarith

#print axioms label_transfer
#print axioms ternary
#print axioms five_labels
#print axioms bounded
#print axioms point
#print axioms aggregate
#print axioms clip_bounded
#print axioms cancel
#print axioms transfer
#print axioms balance
#print axioms events
end TwoLaws
