import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite components of the adaptive locality argument.
A compatible tape is one which reproduces the transcript when fed its
answers. The product condition and the oracle coupling remain informal. -/
noncomputable section
namespace Locality
open Finset

/-- The server filter cancels from the posterior on a consistent path.
The event can, for example, be output of a fixed bit. -/
theorem posterior {Tape : Type} [Fintype Tape] (p : Tape → ℝ)
    (client event : Tape → Prop) [DecidablePred client] [DecidablePred event]
    (server : Prop) [Decidable server] (ok : server) :
    (∑ r, if (client r ∧ server) ∧ event r then p r else 0) /
      (∑ r, if client r ∧ server then p r else 0) =
    (∑ r, if client r ∧ event r then p r else 0) /
      (∑ r, if client r then p r else 0) := by simp [ok]

/-- A change to the experiment before and after posterior decoding
costs two coupling errors. Replacing the requested transcript costs d. -/
theorem transfer {a b c e τ d ε : ℝ}
    (real : a ≤ ε) (resample : |b - a| ≤ τ) (restore : |c - b| ≤ τ)
    (replace : |e - c| ≤ d) : e ≤ ε + 2 * τ + d := by
  linarith [(abs_le.mp resample).2, (abs_le.mp restore).2, (abs_le.mp replace).2]

/-- Probability of inclusion on one fresh tape but none of m training tapes. -/
theorem miss (m : ℕ) (a : ℝ) (hb : a ≤ 1) :
    ((m : ℝ) + 1) * (a * (1-a)^m) ≤ 1 := by
  suffices h : ((m : ℝ) + 1) * (a * (1-a)^m) + (1-a)^(m+1) ≤ 1 by
    linarith [pow_nonneg (sub_nonneg.mpr hb) (m+1)]
  induction m with
  | zero => simp
  | succ m ih =>
    have nonneg : 0 ≤ ((m : ℝ) + 1) * a^2 * (1-a)^m :=
      mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hb) m)
    push_cast
    simp only [pow_succ] at ih ⊢
    nlinarith

/-- With the client fixed, distinct transcripts conflict on some common
address (take the first unequal reply). Counting all completions of each
partial table gives the sharp cardinality bound, regardless of repeats. -/
theorem transcriptCount {T A : Type} [Fintype T] [Fintype A]
    (read : T → Finset A) (reply : T → A → Bool) (l : ℕ)
    (budget : ∀ t, (read t).card ≤ l)
    (conflict : ∀ t u, t ≠ u → ∃ a, a ∈ read t ∧ a ∈ read u ∧ reply t a ≠ reply u a) :
    Fintype.card T ≤ 2^l := by
  classical
  let f (z : T × (A → Bool)) : (A → Bool) × (Fin l → Bool) :=
    (fun a => if a ∈ read z.1 then reply z.1 a else z.2 a,
     fun i => if h : i.val < (read z.1).card
              then z.2 ((Fintype.equivFin ↥(read z.1)).symm ⟨i.val, by simpa using h⟩)
              else false)
  have fi : Function.Injective f := by
    rintro ⟨t,v⟩ ⟨u,w⟩ eq
    have one := congrArg Prod.fst eq
    have two := congrArg Prod.snd eq
    have same : t = u := by
      by_contra h
      obtain ⟨a, ht, hu, diff⟩ := conflict t u h
      exact diff (by simpa [f, ht, hu] using congrFun one a)
    subst u
    have vw : v = w := by
      funext a
      by_cases h : a ∈ read t
      · let j := (Fintype.equivFin ↥(read t)) ⟨a,h⟩
        have hj : j.val < (read t).card := by simpa using j.isLt
        have e := congrFun two ⟨j.val, lt_of_lt_of_le hj (budget t)⟩
        simpa [f, hj, j] using e
      · simpa [f,h] using congrFun one a
    exact congrArg (Prod.mk t) vw
  have c := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at c
  rw [mul_comm (Fintype.card T)] at c
  exact Nat.le_of_mul_le_mul_left c (by positivity)

end Locality

#print axioms Locality.transcriptCount

#print axioms Locality.posterior
#print axioms Locality.transfer
#print axioms Locality.miss
