import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Arithmetic and a norm comparison for the AICR game.
No quantum circuit or security theorem is formalized here. -/
namespace Quorum

/-- n = 5t, f = 2/5, initial control 2t, request t, quorum 3t. -/
theorem counts (t : ℕ) (ht : 0 < t) :
    t + 1 ≤ 2*t ∧ 2*t + t > 2*t ∧ 2*t + t = 5*t - 2*t ∧
      2*t + t ≤ 5*t := by omega

/-- The maximum size after one nonempty phase is 2b - 1.
If the correctness threshold is n - b, this reaches it exactly
in the range n < 3b (under the minority assumption). -/
theorem onePhase (n b : ℕ) (minority : 2*b < n) :
    (∃ start more : ℕ, start ≤ b ∧ 1 ≤ more ∧ more + 1 ≤ b ∧
      start + more ≤ n ∧ n - b ≤ start + more) ↔ n < 3*b := by
  constructor
  · rintro ⟨start, more, a, e, c, d, f⟩
    omega
  · intro h
    exact ⟨b, b - 1, by omega⟩

theorem cumulative (n b start more : ℕ) (minority : 2*b < n)
    (cap : start + more ≤ b) : start + more < n - b := by omega

/-- The isometries agree on the good part. Each sends the bad part
to a vector of norm at most r. -/
theorem disturbance {V : Type} [NormedAddCommGroup V]
    (good x y : V) (r : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(good + x) - (good + y)‖ ≤ 2*r := by
  rw [add_sub_add_left_eq_sub, two_mul]
  exact (norm_sub_le x y).trans (add_le_add hx hy)

end Quorum
#print axioms Quorum.counts
#print axioms Quorum.onePhase
#print axioms Quorum.cumulative
#print axioms Quorum.disturbance
