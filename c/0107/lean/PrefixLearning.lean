import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities for the preprocessing versus locality tradeoff with online learning.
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

/-- S is the surviving mass, Z the scale at a prefix, x its new load,
and H the corresponding joint mass weighted by the mask factor. -/
theorem charged {S Z x w H : ℝ} (hs : S ≤ Z) (hx : 0 ≤ x)
    (defx : Z*x = w*H) : S*x ≤ w*H :=
  (mul_le_mul_of_nonneg_right hs hx).trans_eq defx

/-- A first unrecognized logged call has mass p. -/
theorem light {Z μ p x w H : ℝ} (scale : Z ≤ 64*μ)
    (hp : p ≤ H) (hx : 0 ≤ x) (hw : 0 ≤ w) (defx : Z*x = w*H) :
    w*p ≤ 64*(μ*x) := by
  linarith only [mul_le_mul_of_nonneg_left hp hw,
    mul_le_mul_of_nonneg_right scale hx,defx]

/-- Sum over first-visit positions and prefixes U for one address.
Each leaf of the transcript tree has a load budget f (see sum_gain). -/
theorem discover {U T : Type} [Fintype U] [Fintype T]
    (μ Z p H x : U → ℝ) (law f : T → ℝ) (I : U → T → ℝ)
    (w : ℝ) (hw : 0 ≤ w)
    (scale : ∀ u, Z u ≤ 64*μ u)
    (hp : ∀ u, p u ≤ H u) (hx : ∀ u, 0 ≤ x u)
    (defx : ∀ u, Z u*x u = w*H u) (ht : ∀ t, 0 ≤ law t)
    (mass : ∀ u, μ u = ∑ t, law t*I u t)
    (budget : ∀ t, (∑ u, I u t*x u) ≤ f t) :
    w*(∑ u, p u) ≤ 64*(∑ t, law t*f t) := by
  have h := sum_le_sum (s := (univ : Finset U)) fun u _ =>
    light (scale u) (hp u) (hx u) hw (defx u)
  simp only [← mul_sum] at h
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [mass, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  simpa only [mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (budget t) (ht t)

/-- The weighted sum of all possible visit positions costs at most 2^q-1. -/
theorem positions (q : ℕ) (p : ℕ → ℝ) (hp : ∀ j, p j ≤ 1) :
    ∑ j ∈ range q, (2:ℝ)^j*p j ≤ 2^q-1 := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_left (hp n) (show (0:ℝ) ≤ 2^n by positivity)]

/-- A heavy query uses one fair branch. For a fixed compatible path,
the retained probability is at least half its previous value. -/
theorem survival (p : ℕ → ℝ) (base : p 0 = 1)
    (step : ∀ j, p j ≤ 2*p (j+1)) (q : ℕ) :
    1 ≤ (2:ℝ)^q*p q := by
  induction q with
  | zero => simp [base]
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (step n) (by positivity))

/-- Drop-tail calculation for the dyadic exponent. Here a = 2^(e-1)
and b = 2^(e-h) with h positive. -/
theorem drop_mass {T : Type} (s : Finset T) (μ Q : T → ℝ)
    (a b root ref : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (parent : a*root ≤ ref) (child : ∀ v ∈ s, μ v ≤ b*Q v)
    (tree : ∑ v ∈ s, Q v ≤ root) :
    a*(∑ v ∈ s, μ v) ≤ b*ref := by
  have h := sum_le_sum child
  rw [← mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left tree hb)
  linarith only [mul_le_mul_of_nonneg_left h' ha, mul_le_mul_of_nonneg_left parent hb]

/-- Sign and unary codes for the changes in successive exponents. -/
theorem code_length (e : ℕ → ℝ) (base : e 0 = 0) (n : ℕ) :
    ∑ j ∈ range n, (2+|e (j+1)-e j|) =
      2*(n:ℝ)+e n+2*∑ j ∈ range n, max (e j-e (j+1)) 0 := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ]
    rcases le_total (e n) (e (n+1)) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring

/-- Telescope expected discoveries in the log over the training runs. -/
theorem missed {w : ℝ} (n : ℕ) (cost covered : ℕ → ℝ)
    (hw : 0 < w)
    (base : covered 0 = 0)
    (step : ∀ j, j < n → w*cost j ≤ 64*(covered (j+1)-covered j))
    (cap : 4096*covered n ≤ (n:ℝ)*w) :
    ∑ j ∈ range n, cost j ≤ (n : ℝ)/64 := by
  have h := sum_le_sum (s := range n) fun j hj => step j (mem_range.mp hj)
  rw [← mul_sum, ← mul_sum, sum_range_sub, base, sub_zero] at h
  apply le_of_mul_le_mul_left _ hw
  linarith only [h,cap]

theorem error {ε δ miss bad overflow : ℝ}
    (he : ε ≤ 1/20) (hd : δ ≤ 1/32)
    (hm : miss ≤ 1/64) (hb : bad ≤ 1/64) (ho : overflow ≤ 1/64) :
    ε+2*(miss+bad+overflow)+δ < 1/4 := by linarith

/-- Assemble the constants, with L = locality + probe bound and M = 2^q.
The information-theoretic implication for small error is an explicit
hypothesis. This result is conditional on the stated finite estimates. -/
theorem tradeoff {N P L M w b ε δ bad overflow : ℝ}
    (n : ℕ) (cost covered : ℕ → ℝ) (hN : 256 ≤ N)
    (hn : 0 < (n:ℝ)) (hl : 0 < L) (hm : 0 < M)
    (hw : 0 < w) (scale : 4096*M*w=N)
    (lower : N ≤ 256*(n:ℝ)*L) (upper : 128*(n:ℝ)*L ≤ N)
    (base : covered 0 = 0)
    (step : ∀ j, j < n → w*cost j ≤ 64*(covered (j+1)-covered j))
    (cap : covered n ≤ P)
    (he : ε ≤ 1/20) (hd : δ ≤ 1/32)
    (hb : bad ≤ 1/64) (ho : overflow ≤ 1/64)
    (length : b ≤ 7*(n:ℝ)*L+N/64+1)
    (entropy : ε+2*((∑ j ∈ range n, cost j)/(n:ℝ)+bad+overflow)+δ < 1/4 →
      N/8 ≤ b) :
    N^2 < 2^32*M*P*L := by
  have large : (n:ℝ)*w < 4096*P := by
    by_contra! h
    have avg := missed n cost covered hw base step (by linarith)
    have am : (∑ j ∈ range n, cost j)/(n:ℝ) ≤ 1/64 :=
      (div_le_iff₀ hn).mpr (by linarith)
    linarith [entropy (error he hd am hb ho)]
  have h₁ := mul_lt_mul_of_pos_right large (mul_pos hm hl)
  have h₂ := mul_le_mul_of_nonneg_right lower (show 0 ≤ N by linarith)
  rw [← scale] at h₂
  rw [← scale]
  linarith only [h₁,h₂]

#print axioms tradeoff
#print axioms sum_gain
#print axioms bad_prefix
#print axioms crossings
#print axioms charged
#print axioms light
#print axioms discover
#print axioms positions
#print axioms survival
#print axioms drop_mass
#print axioms code_length
#print axioms missed
#print axioms error
end PrefixLearning
