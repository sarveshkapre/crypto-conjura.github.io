import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite components of the adaptive locality argument.
A compatible tape is one which reproduces the transcript when fed its
answers. The offline conditioning, privacy and entropy steps remain informal. -/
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

/-- A request phase with fixed tapes, fixed server, and retained oracle
values hardwired. Only probes outside the retained set are shown.
The terminal value includes the transcript and private continuation state. -/
inductive Prefix (A B C : Type) where
  | stop (state : C)
  | ask (a : A) (next : B → Prefix A B C)

namespace Prefix
variable {A B C : Type} [DecidableEq A]
def run (u : A → B) : Prefix A B C → C × Finset A
  | .stop z => (z, ∅)
  | .ask a next =>
    let rest := run u (next (u a))
    (rest.1, insert a rest.2)

/-- Replay uses only previously visited addresses, even with repeated calls. -/
theorem replay (p : Prefix A B C) (u v : A → B)
    (agree : ∀ a ∈ (run u p).2, v a = u a) : run v p = run u p := by
  induction p with
  | stop z => rfl
  | ask a next ih =>
    have h : v a = u a := agree a (by simp [run])
    have sub : run v (next (u a)) = run u (next (u a)) :=
      ih (u a) (fun b hb => agree b (by simp [run, hb]))
    simp [run, h, sub]

def keep (s : Finset A) (u v : A → B) : A → B :=
  fun a => if a ∈ s then u a else v a

def swapUnused (p : Prefix A B C) (z : (A → B) × (A → B)) :=
  let s := (run z.1 p).2
  (keep s z.1 z.2, keep s z.2 z.1)

theorem first (p : Prefix A B C) (z : (A → B) × (A → B)) :
    run (swapUnused p z).1 p = run z.1 p := by
  apply replay
  intro a ha
  simp [swapUnused, keep, ha]

theorem twice (p : Prefix A B C) : Function.Involutive (swapUnused p) := by
  intro z
  change (keep (run (swapUnused p z).1 p).2 (swapUnused p z).1 (swapUnused p z).2,
          keep (run (swapUnused p z).1 p).2 (swapUnused p z).2 (swapUnused p z).1) = z
  rw [first]
  apply Prod.ext <;> funext a <;> by_cases h : a ∈ (run z.1 p).2 <;>
    simp [swapUnused, keep, h]

/-- Summing over two independent uniform tables, the joint law of the
prefix and a completion with fresh unused entries equals that of the
prefix and its own table. The test g can compute any local suffix. -/
theorem jointLaw [Fintype A] [Fintype B] (p : Prefix A B C)
    (g : (C × Finset A) → (A → B) → ℝ) :
    (∑ z : (A → B) × (A → B),
      g (run z.1 p) (keep (run z.1 p).2 z.1 z.2)) =
    ∑ z : (A → B) × (A → B), g (run z.1 p) z.1 := by
  let e : Equiv.Perm ((A → B) × (A → B)) :=
    ⟨swapUnused p, swapUnused p, twice p, twice p⟩
  have h := Equiv.sum_comp e (fun z => g (run z.1 p) z.1)
  change (∑ z : (A → B) × (A → B),
    g (run (swapUnused p z).1 p) (swapUnused p z).1) = _ at h
  simp_rw [first] at h
  exact h

end Prefix

/-- A node also records a prediction of whether the probe belongs to the
offline log. Prior replies, cached calls and the tape may all affect this
label, since the tree can unfold a different continuation at every node. -/
inductive Marked (A B C : Type) where
  | stop (state : C)
  | ask (addr : A) (guess : Bool) (next : B → Marked A B C)

namespace Marked
variable {A B C : Type} [DecidableEq A]

def trace (u v : A → B) : Marked A B C → C × Finset A
  | .stop z => (z, ∅)
  | .ask a g next =>
    let rest := trace u v (next (if g then u a else v a))
    (rest.1, if g then rest.2 else insert a rest.2)

def correctOnPath (s : Finset A) (h : A → B) : Marked A B C → Prop
  | .stop _ => True
  | .ask a g next => (g = decide (a ∈ s)) ∧ correctOnPath s h (next (h a))

def erase : Marked A B C → Prefix A B C
  | .stop z => .stop z
  | .ask a _ next => .ask a (fun b => erase (next b))

/-- Correctness is needed only along the honest path. The returned set is
exactly the set to patch before evaluating the unrestricted local suffix. -/
theorem agree (s : Finset A) (u v : A → B) (p : Marked A B C)
    (good : correctOnPath s (Prefix.keep s u v) p) :
    trace u v p =
      let z := Prefix.run (Prefix.keep s u v) (erase p)
      (z.1, z.2 \ s) := by
  induction p with
  | stop z => simp [trace, erase, Prefix.run]
  | ask a g next ih =>
    rw [correctOnPath] at good
    obtain ⟨hg, sub⟩ := good
    subst g
    have eq := ih _ sub
    by_cases ha : a ∈ s
    · simp [Prefix.keep, ha] at eq
      simp [trace, erase, Prefix.run, Prefix.keep, ha, eq]
      ext x
      by_cases hx : x = a <;> simp [hx, ha]
    · simp [Prefix.keep, ha] at eq
      simp [trace, erase, Prefix.run, Prefix.keep, ha, eq]
      ext x
      by_cases hx : x = a <;> simp [hx, ha]
end Marked

/-- Finite bound for the probability of a false positive on at least one
of q fixed nonmembers. Each has a set of bad seeds of at most half size.
The r seed choices are independent and uniform. -/
theorem filterCount {S : Type} [DecidableEq S] [Fintype S] (q r : ℕ) (bad : Fin q → Finset S)
    (half : ∀ i, 2 * (bad i).card ≤ Fintype.card S) :
    2^r * Fintype.card {z : Fin r → S // ∃ i, ∀ j, z j ∈ bad i} ≤
      q * (Fintype.card S)^r := by
  classical
  let X := {z : Fin r → S // ∃ i, ∀ j, z j ∈ bad i}
  let f (x : X) : (i : Fin q) × (Fin r → ↥(bad i)) :=
    ⟨x.property.choose, fun j => ⟨x.val j, x.property.choose_spec j⟩⟩
  let proj (y : (i : Fin q) × (Fin r → ↥(bad i))) : Fin r → S :=
    fun j => (y.2 j).val
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg proj he)
  refine le_trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective f hi)) ?_
  rw [Fintype.card_sigma, Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin q, Fintype.card S ^ r := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← mul_pow]
      exact Nat.pow_le_pow_left (half i) r
    _ = _ := by simp

/-- One loss for the suffix and one change of law per transcript. -/
theorem transfer {a b c e τ d ε : ℝ}
    (patched : a ≤ ε + τ) (toReal : |b - a| ≤ τ)
    (privacy : |c - b| ≤ d) (reference : |e - c| ≤ τ) :
    e ≤ ε + 3 * τ + d := by
  linarith [(abs_le.mp toReal).2, (abs_le.mp privacy).2, (abs_le.mp reference).2]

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

#print axioms Locality.Prefix.jointLaw
#print axioms Locality.posterior
#print axioms Locality.transfer
#print axioms Locality.miss
#print axioms Locality.Marked.agree
#print axioms Locality.filterCount
