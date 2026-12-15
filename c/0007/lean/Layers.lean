import Sharp

/-! A direct formulation of AICR c/0007 with one table per level.
The table within a level can depend arbitrarily on the node and answer.
Nodes may be numbered afresh at each level, padding to width W. -/
open Finset
open scoped BigOperators
noncomputable section
namespace Layers

structure Level (X M : Type) where
  label : X
  edge : M → X → M

variable {X M : Type}

def walk (l : List (Level X M)) (s : M) (f : X → X) : M :=
  l.foldl (fun z a => a.edge z (f a.label)) s

def lookup [DecidableEq X] : List (Level X M) → X → M → X → M
  | [], _, z, _ => z
  | a :: l, x, z, v => if x = a.label then a.edge z v else lookup l x z v

lemma run_tables (u v : X → M → X → M) (l : List X) (s : M) (f : X → X)
    (same : ∀ x ∈ l, ∀ z, u x z (f x) = v x z (f x)) :
    ReadOnce.run u l s f = ReadOnce.run v l s f := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [ReadOnce.run, List.foldl_cons, same x List.mem_cons_self]
    exact ih _ (fun y hy => same y (List.mem_cons_of_mem _ hy))

theorem walk_eq [DecidableEq X] (l : List (Level X M))
    (h : (l.map Level.label).Nodup) (s : M) (f : X → X) :
    walk l s f = ReadOnce.run (lookup l) (l.map Level.label) s f := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have away : ∀ x ∈ l.map Level.label, x ≠ a.label := by
      intro x hx he
      exact h.1 (he ▸ hx)
    change walk l (a.edge s (f a.label)) f =
      ReadOnce.run (lookup (a :: l)) (l.map Level.label)
        (lookup (a :: l) a.label s (f a.label)) f
    rw [ih h.2]
    have hit : lookup (a :: l) a.label s (f a.label) = a.edge s (f a.label) := by
      simp [lookup]
    rw [hit]
    apply run_tables
    intro x hx z
    simp [lookup, away x hx]

/-- Any finite distribution over deterministic programs, independent of
the uniform random function. A coin fixes the DAG including the schedule.
Both conclusions refer to worst-case length T and the original width W.
Dividing the real inequality by log 2 expresses space in bits. -/
theorem aicr0007 {N W T : ℕ} [NeZero N] {C : Type} [Fintype C] [Nonempty C]
    (p : C → ℝ) (pos : ∀ c, 0 ≤ p c) (mass : ∑ c, p c = 1)
    (l : C → List (Level (Fin N) (Fin W)))
    (unique : ∀ c, ((l c).map Level.label).Nodup)
    (time : ∀ c, (l c).length ≤ T)
    (source : C → Fin W)
    (sink : C → Fin W → Fin N × Fin N × Fin N)
    (hn : 4 ≤ N) (large : 8 ≤ Real.log (N : ℝ))
    (half : 1/2 ≤ ∑ c, p c * (𝔼 f : Fin N → Fin N,
      ReadOnce.success (sink c (walk (l c) (source c) f)) f)) :
    N^2 ≤ 4*T^3 ∧
      (N:ℝ)^2 * Real.log (N:ℝ) ≤ 8*(T:ℝ)^2 * Real.log (W:ℝ) := by
  let v (c : C) : ℝ := 𝔼 f : Fin N → Fin N,
    ReadOnce.success (sink c (walk (l c) (source c) f)) f
  obtain ⟨c, _, mx⟩ := exists_max_image univ v univ_nonempty
  have ok : 1/2 ≤ v c := by
    calc
      1/2 ≤ ∑ i, p i * v i := half
      _ ≤ ∑ i, p i * v c := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (mx i hi) (pos i)
      _ = v c := by rw [← sum_mul, mass, one_mul]
  simp only [v, walk_eq (l c) (unique c)] at ok
  have hc : 4 ≤ Fintype.card (Fin N) := by simpa using hn
  have hl : 8 ≤ Real.log (Fintype.card (Fin N) : ℝ) := by simpa using large
  have hw : Fintype.card (Fin W) ≤ 2^W := by
    simpa only [Fintype.card_fin] using (Nat.lt_two_pow_self (n := W)).le
  have a := (ReadOnce.half_success _ _ (unique c) _ _ W hw hc ok).1
  have b := ReadOnce.bit_half _ _ (unique c) _ _ hc hl ok
  simp only [Fintype.card_fin, List.length_map] at a b
  have hw1 : 1 ≤ W := Nat.succ_le_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) (source c).isLt)
  have wpos := Real.log_nonneg (show (1:ℝ) ≤ W by exact_mod_cast hw1)
  constructor
  · exact a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (time c) _))
  · apply b.trans
    exact mul_le_mul_of_nonneg_right (by gcongr; exact time c) wpos

#print axioms walk_eq
#print axioms aicr0007
end Layers
