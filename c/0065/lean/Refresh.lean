import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite steps of the aggregate refresh lower bound. The transcript
distribution, oracle experiment and hardness assumption are external. -/
noncomputable section
namespace Refresh
open Finset
variable {Shift Vec Image : Type} [AddCommGroup Vec]

/-- For a fixed difference, the compressed image determines the shift. -/
theorem zeroCount [Fintype Image] (s : Finset Shift)
    (bits : Shift → Vec) (inj : Function.Injective bits)
    (image : Shift → Image) (opening : Image → Vec) (fixed : Vec)
    (h : ∀ a ∈ s, bits a - opening (image a) = fixed) :
    s.card ≤ Fintype.card Image := by
  classical
  have hi : Set.InjOn image (↑s : Set Shift) := by
    intro a ha b hb hab
    apply inj
    have e := (h a ha).trans (h b hb).symm
    rw [hab] at e
    simpa only [sub_eq_add_neg, add_left_inj] using e
  rw [← card_image_of_injOn hi]
  exact card_le_univ _

/-- A common commitment evaluation gives a kernel vector. -/
theorem kernel [AddCommGroup Image] (B : Vec →+ Image)
    (a b za zb : Vec) (t y : Image)
    (ha : y = t + B (a - za)) (hb : y = t + B (b - zb)) :
    B ((a - za) - (b - zb)) = 0 := by
  rw [map_sub, sub_eq_zero]
  exact add_left_cancel (ha.symm.trans hb)

/-- Two independent completions of one missing address. -/
theorem twoCopies {T : Type} [Fintype T] (w p : T → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    (∑ i, w i * p i)^2 ≤ ∑ i, w i * (p i)^2 := by
  let m := ∑ i, w i * p i
  have h : 0 ≤ ∑ i, w i * (p i - m)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have eq (i : T) : w i * (p i - m)^2 =
      w i * (p i)^2 - w i * p i * (2 * m) + w i * m^2 := by ring
  simp_rw [eq] at h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, total] at h
  dsimp [m] at h
  nlinarith

end Refresh

#print axioms Refresh.zeroCount
#print axioms Refresh.kernel
#print axioms Refresh.twoCopies
