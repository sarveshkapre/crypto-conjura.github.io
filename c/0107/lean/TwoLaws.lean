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

/-- Pointwise comparison for a fixed ordered mask. V denotes the total
mass for all candidate masks. P is the true transcript mass, and H is its
part with the chosen mask. A and e are the chosen law and its error mass. -/
theorem mask {s A V P H e : ℝ} (hs : 0 < s) (eh : 0 ≤ e)
    (h0 : 0 ≤ H) (ha : H ≤ A) (hp : H ≤ P) (pv : P ≤ V) :
    H - s*V - (2/s)*e ≤ P*((A - 2*e)/(A+s*V)) := by
  have a := h0.trans ha
  have v := (h0.trans hp).trans pv
  rcases (show 0 ≤ A+s*V by positivity).eq_or_lt with hz|hz
  · rw [← hz, div_zero, mul_zero]
    linarith [mul_nonneg hs.le v, mul_nonneg (show 0 ≤ 2/s by positivity) eh]
  have rhs : s*P ≤ A+s*V := by linarith [mul_le_mul_of_nonneg_left pv hs.le]
  have err : P*(2*e) ≤ (2/s)*e*(A+s*V) := by
    have H' := mul_le_mul_of_nonneg_right rhs eh
    field_simp
    nlinarith
  have loss := mul_le_mul_of_nonneg_right (show H ≤ A+s*V from
    ha.trans (le_add_of_nonneg_right (mul_nonneg hs.le v))) (mul_nonneg hs.le v)
  rw [← mul_div_assoc, le_div_iff₀ hz]
  linarith only [err,loss,mul_le_mul_of_nonneg_right hp a]

#print axioms mask

#print axioms bounded
#print axioms point
#print axioms aggregate
end TwoLaws
