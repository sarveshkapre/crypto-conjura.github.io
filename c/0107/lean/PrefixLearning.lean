import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities for the preprocessing versus locality tradeoff.
These declarations take the transcript mass bounds as hypotheses. They
do not formalize the private retrieval model or its information argument.
-/
noncomputable section
namespace PrefixLearning
open Finset

def gain (x d : ℝ) : ℝ := if x+d < 1 then d else 0

/-- Credit a prefix only while the cumulative load stays below one. -/
theorem gain_le (x d : ℝ) :
    min 1 x + gain x d ≤ min 1 (x+d) := by
  unfold gain
  split
  · rename_i h
    rw [min_eq_right h.le]
    exact add_le_add_left (min_le_right 1 x) d
  · rename_i h
    rw [min_eq_left (le_of_not_gt h), add_zero]
    exact min_le_left _ _

theorem sum_gain (load : ℕ → ℝ)
    (base : load 0 = 0) (n : ℕ) :
    ∑ j ∈ range n, gain (load j) (load (j+1)-load j) ≤ min 1 (load n) := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [sum_range_succ]
    have h := gain_le (load n) (load (n+1)-load n)
    rw [add_sub_cancel] at h
    exact le_trans (add_le_add_left ih _) h

/-- First bad prefixes are disjoint, giving the assumed bound on Q. -/
theorem bad_prefix {T : Type} (s : Finset T) (μ Q : T → ℝ)
    (bad : ∀ t ∈ s, 64*μ t ≤ Q t) (prefixFree : ∑ t ∈ s, Q t ≤ 1) :
    ∑ t ∈ s, μ t ≤ 1/64 := by
  have h := sum_le_sum bad
  rw [← mul_sum] at h
  linarith

/-- The total load controls the number of membership bits needed. -/
theorem crossings {A : Type} (s : Finset A) (load : A → ℝ)
    (heavy : ∀ a ∈ s, 1 ≤ load a) :
    (s.card : ℝ) ≤ ∑ a ∈ s, load a := by
  simpa using sum_le_sum heavy

/-- A good prefix of mass μ under the reference and Q under the
uniform mask mixture. M is the number of masks, d is the hazard,
p the true probe mass, and r the remaining uncovered fraction. -/
theorem good_charge {μ Q M d p w r : ℝ} (hq : Q ≤ 64*μ)
    (hp : p ≤ M*(Q*d)) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hw : 0 ≤ w) (hr : 0 ≤ r) :
    w*(r*p) ≤ 64*M*(r*(μ*(w*d))) := by
  have h := hp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq hd) hM)
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr) hw
  linarith only [k]

def update (c f : ℝ) := c+(1-c)*f

theorem coverage {c f : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hf : 0 ≤ f) (hf' : f ≤ 1) :
    c ≤ update c f ∧ update c f ≤ 1 ∧ update c f ≤ c+f := by
  unfold update
  have h : 0 ≤ 1-c := sub_nonneg.mpr hc'
  exact ⟨le_add_of_nonneg_right (mul_nonneg h hf),
    by linarith [mul_le_mul_of_nonneg_left hf' h], by nlinarith⟩

theorem false_positive {A : Type} (s : Finset A) (prob c : A → ℝ)
    (θ B : ℝ) (ht : 0 ≤ θ) (small : ∀ a ∈ s, prob a ≤ θ)
    (hc : ∀ a ∈ s, 0 ≤ c a) (budget : ∑ a ∈ s, c a ≤ B) :
    ∑ a ∈ s, prob a*c a ≤ θ*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left budget ht)
  rw [mul_sum]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (small a ha) (hc a ha)

/-- One address, with the eligible prefixes indexed by U, complete
transcripts by T, and incidence represented by an indicator I. The
column budget is the pathwise bound obtained from sum_gain. -/
theorem discover {U T : Type} [Fintype U] [Fintype T]
    (μ Q d p : U → ℝ) (law f : T → ℝ) (I : U → T → ℝ)
    (M w r : ℝ) (hM : 0 ≤ M) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (good : ∀ u, Q u ≤ 64*μ u)
    (dom : ∀ u, p u ≤ M*(Q u*d u))
    (hd : ∀ u, 0 ≤ d u) (ht : ∀ t, 0 ≤ law t)
    (mass : ∀ u, μ u = ∑ t, law t*I u t)
    (budget : ∀ t, (∑ u, I u t*(w*d u)) ≤ f t) :
    w*(r*(∑ u, p u)) ≤ 64*M*(r*(∑ t, law t*f t)) := by
  have h := sum_le_sum (s := (univ : Finset U)) fun u _ =>
    good_charge (good u) (dom u) (hd u) hM hw hr
  simp only [← mul_sum] at h
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hr
  simp only [mass, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  simpa only [mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (budget t) (ht t)

/-- Telescope expected discoveries in the log over the training runs. -/
theorem missed {M w s : ℝ} (n : ℕ) (cost covered : ℕ → ℝ)
    (hw : 0 < w) (hs : s ≤ (n : ℝ))
    (base : covered 0 = 0)
    (step : ∀ j, j < n → w*cost j ≤ 64*M*(covered (j+1)-covered j))
    (cap : 4096*M*covered n ≤ s*w) :
    ∑ j ∈ range n, cost j ≤ (n : ℝ)/64 := by
  have h := sum_le_sum (s := range n) fun j hj => step j (mem_range.mp hj)
  rw [← mul_sum, ← mul_sum, sum_range_sub, base, sub_zero] at h
  apply le_of_mul_le_mul_left _ hw
  linarith only [h,cap,mul_le_mul_of_nonneg_right hs hw.le]

/-- Growth of the analysis log when preparing the next scale. -/
theorem capacity {P κ s w A B : ℝ} (hp : P ≤ κ*s*w)
    (ha : A ≤ B*s*w) : P+A ≤ (κ+B)*s*w := by
  linarith

theorem error {ε δ miss fp bad overflow high : ℝ}
    (he : ε ≤ 1/20) (hd : δ ≤ 1/32)
    (hm : miss ≤ 1/64) (hf : fp ≤ 1/64) (hb : bad ≤ 1/64)
    (ho : overflow ≤ 1/64) (hh : high ≤ 1/64) :
    ε+2*(miss+fp+bad+overflow+high)+δ < 1/4 := by linarith

#print axioms sum_gain
#print axioms bad_prefix
#print axioms crossings
#print axioms good_charge
#print axioms coverage
#print axioms false_positive
#print axioms discover
#print axioms missed
#print axioms capacity
#print axioms error
end PrefixLearning
