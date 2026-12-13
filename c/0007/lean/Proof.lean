import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The fixed-schedule three-collision bound (AICR c/0007)

A uniform random function has no algebraic assumptions. A read-once
oblivious schedule is a list with no duplicates. Giving a separate transition
function to each queried label permits different transitions on every level.
All possible node labels at a level fit in one type M. Arbitrary triples may
be returned, even if some output labels never appeared in the list.

Main results: `triple_bound`, `randomized_bound` and `half_success`. The
stronger adaptive and multiple-output arguments in the note are separate.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace ReadOnce
variable {X M : Type} [Fintype X] [Nonempty X] [LinearOrder X] [Fintype M]


/-- Number of successful guesses, indexed by the returned label. -/
def score (d f : X → X) (U : Finset X) : ℕ :=
  ∑ x ∈ U, if d (f x) = x then 1 else 0

omit [Fintype X] [Nonempty X] in
lemma score_le (d f : X → X) (U : Finset X) : score d f U ≤ U.card := by
  simpa [score] using (sum_le_sum (s := U) (fun x _ =>
    show (if d (f x) = x then 1 else 0 : ℕ) ≤ 1 by split <;> simp))

/-- For a fixed decoder the preimage fibers partition the possible answers.
Each independent input contributes a factor 1 + its fiber proportion. -/
lemma exp_score (d : X → X) :
    (𝔼 f : X → X, (2:ℝ) ^ score d f univ) ≤ 3 := by
  let w (x v : X) : ℝ := 1 + if d v = x then 1 else 0
  let n := (Fintype.card X : ℝ)
  have hn : 0 < n := by unfold n; positivity
  let p (x : X) := (∑ v : X, if d v = x then (1 : ℝ) else 0) / n
  have hp : ∑ x, p x = 1 := by
    unfold p
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    simp [n, Fintype.card_ne_zero]
  have hw (x : X) : ∑ v, w x v ≤ n * Real.exp (p x) := by
    calc
      _ = n * (p x + 1) := by
        simp only [w, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, p]
        change n + _ = _
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn.le
  have hs (f : X → X) : (2:ℝ) ^ score d f univ = ∏ x, w x (f x) := by
    unfold score
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro x _
    unfold w
    split <;> norm_num
  simp_rw [Fintype.expect_eq_sum_div_card, hs]
  rw [← Fintype.prod_sum w, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∏ x, n * Real.exp (p x) := by
      apply prod_le_prod₀
      · intro x _
        apply sum_nonneg
        intro v _
        unfold w
        split <;> norm_num
      · exact fun x _ => hw x
    _ = Real.exp 1 * (Fintype.card (X → X) : ℝ) := by
      rw [prod_mul_distrib, ← Real.exp_sum, hp, prod_const, card_univ, Fintype.card_fun,
        Nat.cast_pow, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)


/-- Even a state selected after seeing the full function can only choose
among at most 2^s decoders. Pay for that choice by summing their moments. -/
lemma score_memory (D : M → X → X) (m : (X → X) → M) (U : Finset X)
    (s : ℕ) (width : Fintype.card M ≤ 2 ^ s) :
    (𝔼 f : X → X, (score (D (m f)) f U : ℝ)) ≤ s + 3 := by
  let H (a : M) (f : X → X) := (2:ℝ) ^ score (D a) f univ
  have step (f : X → X) :
      (score (D (m f)) f U : ℝ) ≤ s + (∑ a, H a f) / 2^s := by
    let r := score (D (m f)) f U
    have hm : r ≤ score (D (m f)) f univ := by
      exact sum_le_sum_of_subset (subset_univ _)
    have hp : (2:ℝ)^r ≤ ∑ a, H a f := by
      apply le_trans _ (single_le_sum (f := fun a => H a f)
        (fun a _ => by unfold H; positivity) (mem_univ (m f)))
      exact pow_le_pow_right₀ (by norm_num) hm
    apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_right hp (by positivity)) _)
    change (r:ℝ) ≤ s + (2:ℝ)^r / 2^s
    rcases le_total r s with h | h
    · exact le_add_of_le_of_nonneg (by exact_mod_cast h) (by positivity)
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk, Nat.cast_add, pow_add, mul_div_cancel_left₀ _ (by positivity)]
      exact add_le_add_right (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le) _
  apply le_trans (expect_le_expect (fun f _ => step f))
  rw [expect_add_distrib, Fintype.expect_const, ← expect_div, expect_sum_comm]
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _ : M, (3:ℝ) := sum_le_sum (fun a _ => exp_score (D a))
    _ = (Fintype.card M : ℝ) * 3 := by simp
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast width) (by norm_num)


/-- Average over an additional independent tape, after any involution. -/
lemma exchange {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (e : A × B → A × B) (he : Function.Involutive e) (g : A → ℝ) :
    (𝔼 a, g a) = 𝔼 a, 𝔼 b, g (e (a,b)).1 := by
  let p := he.toPerm
  have h := Fintype.expect_equiv p (fun ab => g (e ab).1) (fun ab => g ab.1)
    (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

lemma refresh (j : X) (g : (X → X) → ℝ) :
    (𝔼 f, g f) = 𝔼 f, 𝔼 v, g (Function.update f j v) := by
  let e : (X → X) × X → (X → X) × X :=
    fun a => (Function.update a.1 j a.2, a.1 j)
  apply exchange e _ g
  rintro ⟨f,v⟩
  simp [e]

def joinAt (U : Finset X) (f g : X → X) (x : X) := if x ∈ U then f x else g x

lemma freeze (U : Finset X) (g : (X → X) → ℝ) :
    (𝔼 f, g f) = 𝔼 u, 𝔼 f, g (joinAt U f u) := by
  let e : (X → X) × (X → X) → (X → X) × (X → X) :=
    fun a => (joinAt U a.2 a.1, joinAt U a.1 a.2)
  apply exchange e _ g
  rintro ⟨f,v⟩
  apply Prod.ext <;> funext x <;> by_cases h : x ∈ U <;> simp [e, joinAt, h]

lemma twoFresh (j k : X) (g : (X → X) → ℝ) :
    (𝔼 f, g f) =
    𝔼 f, 𝔼 v, 𝔼 w, g (Function.update (Function.update f j v) k w) := by
  rw [refresh k g]
  exact refresh j (fun f => 𝔼 w, g (Function.update f k w))

omit [Nonempty X] in
/-- Count the same correct guesses by the common answer. -/
lemma by_value (d f : X → X) (U : Finset X) :
    (∑ v, if d v ∈ U ∧ f (d v) = v then (1 : ℝ) else 0) =
      (score d f U : ℝ) := by
  have h (v : X) :
      (if d v ∈ U ∧ f (d v) = v then (1:ℝ) else 0) =
      ∑ x ∈ U, if d v = x then (if f x = v then (1:ℝ) else 0) else 0 := by
    rw [sum_ite_eq]
    simp only [ite_and]
  simp_rw [h]
  rw [sum_comm]
  unfold score
  push_cast
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro v _ hne
    simp [Ne.symm hne]
  · simp

lemma score_both (D : M → X → X) (m : (X → X) → M) (U Q : Finset X)
    (hU : U ⊆ Q) (s : ℕ) (width : Fintype.card M ≤ 2 ^ s) :
    (𝔼 f : X → X, (score (D (m f)) f U : ℝ)) ≤ min (Q.card : ℝ) (s+3) := by
  refine le_min (expect_le univ_nonempty ?_) (score_memory D m U s width)
  intro f _
  exact_mod_cast (score_le _ _ U).trans (card_le_card hU)


def pay (j k : X) (U : Finset X) (a : (X → X) → X) (f : X → X) : ℝ :=
  if f j = f k ∧ a f ∈ U ∧ f (a f) = f j then 1 else 0

/-- A cut separates the data used by the encoder and the continuation.
The latter may inspect the entire complementary oracle. -/
lemma cut (j k : X) (hne : j ≠ k) (U Q : Finset X)
    (hj : j ∉ U) (hk : k ∉ U) (hU : U ⊆ Q)
    (s : ℕ) (width : Fintype.card M ≤ 2 ^ s)
    (a : (X → X) → X) (m : (X → X) → M) (d : M → (X → X) → X)
    (splitAt : ∀ f g, a (joinAt U f g) = d (m f) g) :
    (𝔼 f, pay j k U a f) ≤ min (Q.card : ℝ) (s+3) / (Fintype.card X : ℝ)^2 := by
  rw [freeze U]
  -- Refresh only the two late answers, leaving the prefix untouched.
  rw [twoFresh j k]
  apply expect_le univ_nonempty
  intro g _
  let D (z : M) (v : X) := d z (Function.update (Function.update g j v) k v)
  have he (v w : X) (f : X → X) :
      pay j k U a (joinAt U f (Function.update (Function.update g j v) k w)) =
      if v = w then
        (if D (m f) v ∈ U ∧ f (D (m f) v) = v then (1 : ℝ) else 0)
      else 0 := by
    unfold pay
    rw [splitAt]
    by_cases h : v = w
    · subst w
      by_cases h' : D (m f) v ∈ U <;>
        simp [joinAt, hj, hk, Function.update_of_ne hne, ← show
          D (m f) v = d (m f) (Function.update (Function.update g j v) k v) from rfl, h']
    · simp [joinAt, hj, hk, Function.update_of_ne hne, h]
  simp_rw [he]
  rw [show (𝔼 v : X, 𝔼 w : X, 𝔼 f : X → X, if v = w then
            (if D (m f) v ∈ U ∧ f (D (m f) v) = v then (1:ℝ) else 0) else 0) =
      (𝔼 f : X → X, (score (D (m f)) f U : ℝ)) / (Fintype.card X : ℝ)^2 from ?_]
  · exact div_le_div_of_nonneg_right (score_both D m U Q hU s width) (by positivity)
  simp_rw [expect_comm (univ : Finset X) (univ : Finset (X → X))]
  rw [expect_div]
  apply expect_congr rfl
  intro f _
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_ite_eq, div_eq_mul_inv, ← sum_mul]
  rw [by_value]
  ring


def win (u : X × X × X) (f : X → X) : ℝ :=
  if u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧ f u.1 = f u.2.1 ∧ f u.2.1 = f u.2.2 then 1 else 0

def inside (Q : Finset X) (u : X × X × X) : Prop :=
  u.1 ∈ Q ∧ u.2.1 ∈ Q ∧ u.2.2 ∈ Q

instance instInside (Q : Finset X) (u : X × X × X) : Decidable (inside Q u) := by
  unfold inside; infer_instance

def guess (Q : Finset X) (u : X × X × X) (f : X → X) : ℝ :=
  if inside Q u then 0 else win u f

lemma absent (Q : Finset X) (f : X → X) (a b : X) (ha : a ∉ Q) (hab : a ≠ b) :
    (𝔼 g, if joinAt Q f g a = joinAt Q f g b then (1:ℝ) else 0)
    = 1 / (Fintype.card X : ℝ) := by
  rw [refresh a]
  simp only [joinAt, ite_eq_right ha, Function.update_self, Function.update_of_ne hab.symm]
  simp_rw [Fintype.expect_eq_sum_div_card (ι := X), Fintype.sum_ite_eq']
  rw [Fintype.expect_const]

lemma unseen (Q : Finset X) (o : (X → X) → X × X × X)
    (ho : ∀ f g, o (joinAt Q f g) = o f) :
    (𝔼 f, guess Q (o f) f) ≤ 1 / (Fintype.card X : ℝ) := by
  rw [freeze Q, expect_comm]
  apply expect_le univ_nonempty
  intro f _
  simp_rw [ho]
  obtain ⟨a,b,c⟩ := o f
  by_cases h : a < b ∧ b < c ∧ ¬ inside Q (a,b,c)
  · obtain ⟨x,y,hx,hne,hxy⟩ : ∃ x y : X, x ∉ Q ∧ x ≠ y ∧
        ∀ g : X → X, g a = g b → g b = g c → g x = g y := by
      by_cases ha : a ∈ Q
      · by_cases hb : b ∈ Q
        · exact ⟨c,b,fun hc => h.2.2 ⟨ha,hb,hc⟩,h.2.1.ne',fun _ _ hbc => hbc.symm⟩
        · exact ⟨b,c,hb,h.2.1.ne,fun _ _ hbc => hbc⟩
      · exact ⟨a,b,ha,h.1.ne,fun _ hab _ => hab⟩
    rw [← absent Q f x y hx hne]
    apply expect_le_expect
    intro g _
    simp only [guess, ite_eq_right h.2.2, win]
    split
    · next hh => rw [ite_eq_left (hxy _ hh.2.2.1 hh.2.2.2)]
    · split <;> norm_num
  · apply expect_le univ_nonempty
    intro g _
    simp only [guess, win]
    split
    · positivity
    · next hno =>
      rw [ite_eq_right (fun hh => h ⟨hh.1, hh.2.1, hno⟩)]
      positivity


/-- A query list in increasing schedule order. X is the input and output
alphabet. At each level the queried label is fixed, and its own transition
function may use all of the current state and the new answer. -/
def run (step : X → M → X → M) (l : List X) (z : M) (f : X → X) : M :=
  l.foldl (fun a x => step x a (f x)) z

omit [Fintype X] [Nonempty X] [LinearOrder X] [Fintype M] in
lemma run_congr (step : X → M → X → M) (l : List X) (z : M) (f g : X → X)
    (h : ∀ x ∈ l, f x = g x) : run step l z f = run step l z g := by
  induction l generalizing z with
  | nil => rfl
  | cons x l ih =>
    simp only [run, List.foldl_cons, h x List.mem_cons_self]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

omit [Fintype X] [Nonempty X] in
lemma divide (l : List X) (hl : l.Pairwise (· < ·)) (j : X) :
    ∃ b c : List X, l = b ++ c ∧ (∀ x ∈ b, x < j) ∧ (∀ x ∈ c, j ≤ x) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hl
    rcases lt_or_ge x j with h | h
    · obtain ⟨b,c,hbc,hb,hc⟩ := ih ht
      exact ⟨x::b,c,by rw [hbc]; rfl, List.forall_mem_cons.mpr ⟨h,hb⟩,hc⟩
    · exact ⟨[],x::l,rfl,by simp,List.forall_mem_cons.mpr
        ⟨h, fun i hi => h.trans (hx i hi).le⟩⟩


def before (Q : Finset X) (j : X) := Q.filter (· < j)

def charge (Q : Finset X) (a : (X → X) → X) (j k : X) (f : X → X) : ℝ :=
  if j < k then pay j k (before Q j) a f else 0

omit [Fintype X] [Nonempty X] in
lemma charge_nonneg (Q : Finset X) (a : (X → X) → X) (j k : X) (f : X → X) :
    0 ≤ charge Q a j k f := by
  unfold charge pay
  split_ifs <;> norm_num

omit [Fintype X] [Nonempty X] in
/-- A successful fully queried triple pays at its two later labels. -/
lemma account (Q : Finset X) (o : (X → X) → X × X × X) (f : X → X) :
    win (o f) f ≤ guess Q (o f) f +
      ∑ j ∈ Q, ∑ k ∈ Q, charge Q (fun t => (o t).1) j k f := by
  let a := fun t => (o t).1
  have h0 (j : X) : 0 ≤ ∑ k ∈ Q, charge Q a j k f :=
    sum_nonneg (fun k _ => charge_nonneg _ _ _ _ _)
  by_cases h : inside Q (o f)
  · unfold guess
    rw [ite_eq_left h, zero_add]
    apply le_trans _ (single_le_sum (f := fun j => ∑ k ∈ Q, charge Q a j k f)
      (fun j _ => h0 j) h.2.1)
    apply le_trans _ (single_le_sum (f := fun k => charge Q a (o f).2.1 k f)
      (fun k _ => charge_nonneg _ _ _ _ _) h.2.2)
    unfold win
    split
    · next hw =>
      simp [charge, hw.2.1, pay, before, a, h.1, hw.1, hw.2.2.2, hw.2.2.1]
    · exact charge_nonneg _ _ _ _ _
  · unfold guess
    rw [ite_eq_right h]
    exact le_add_of_nonneg_right (sum_nonneg (fun j _ => h0 j))

lemma one_pair (step : X → M → X → M) (l : List X) (hl : l.Pairwise (· < ·))
    (z : M) (out : M → X × X × X) (s : ℕ) (width : Fintype.card M ≤ 2 ^ s)
    (j k : X) :
    (𝔼 f, charge l.toFinset (fun t => (out (run step l z t)).1) j k f) ≤
      min (l.toFinset.card : ℝ) (s+3) / (Fintype.card X : ℝ)^2 := by
  by_cases hjk : j < k
  · simp only [charge, ite_eq_left hjk]
    obtain ⟨b,c,hbc,hb,hc⟩ := divide l hl j
    apply cut j k hjk.ne _ l.toFinset (by simp)
      (by simp [not_lt.mpr hjk.le]) (filter_subset _ _) s width _
      (run step b z) (fun m g => (out (run step c m g)).1)
    intro f g
    subst l
    let F := joinAt (before (b ++ c).toFinset j) f g
    have he : run step b z F = run step b z f := by
      apply run_congr
      intro x hx
      simp [F, joinAt, before, hx, hb x hx]
    have hd : run step c (run step b z f) F = run step c (run step b z f) g := by
      apply run_congr
      intro x hx
      simp [F, joinAt, before, not_lt.mpr (hc x hx)]
    change (out (run step (b ++ c) z F)).1 = _
    have ha : run step (b ++ c) z F = run step c (run step b z F) F :=
      List.foldl_append
    rw [ha, he, hd]
  · simp only [charge, ite_eq_right hjk, expect_const_zero]
    exact div_nonneg (le_min (by positivity) (by positivity)) (by positivity)

/-- Finite success bound with distinct query labels listed in schedule order.
The sink tuple is written in increasing order. -/
theorem ordered_bound (step : X → M → X → M) (l : List X) (hl : l.Pairwise (· < ·))
    (z : M) (out : M → X × X × X) (s : ℕ) (width : Fintype.card M ≤ 2 ^ s) :
    (𝔼 f : X → X, win (out (run step l z f)) f) ≤
    1 / (Fintype.card X : ℝ) + (l.length : ℝ)^2 *
      min (l.length : ℝ) (s + 3) / (Fintype.card X : ℝ)^2 := by
  let o := fun f => out (run step l z f)
  let Q := l.toFinset
  have ho : ∀ f g, o (joinAt Q f g) = o f := by
    intro f g
    apply congrArg out
    apply run_congr
    intro x hx
    simp [joinAt,Q,hx]
  have hq : Q.card = l.length :=
    List.toFinset_card_of_nodup (hl.imp (fun h => ne_of_lt h))
  apply le_trans (expect_le_expect (fun f _ => account Q o f))
  rw [expect_add_distrib]
  apply add_le_add (unseen Q o ho)
  simp_rw [expect_sum_comm]
  apply le_trans (sum_le_sum (fun j _ => sum_le_sum (fun k _ =>
    one_pair step l hl z out s width j k)))
  change (∑ _ ∈ Q, ∑ _ ∈ Q, min (Q.card : ℝ) (s+3) / (Fintype.card X : ℝ)^2) ≤ _
  rw [sum_const, sum_const, hq, nsmul_eq_mul, nsmul_eq_mul]
  exact le_of_eq (by ring)


/-- Actual success indicator. There is no order restriction on sink labels. -/
def success {A : Type} (u : A × A × A) (f : A → A) : ℝ := by
  classical
  exact if u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 ∧
    f u.1 = f u.2.1 ∧ f u.2.1 = f u.2.2 then 1 else 0

def arrange (u : X × X × X) : X × X × X :=
  let (a,b,c) := u
  if a < b then
    if b < c then (a,b,c) else if a < c then (a,c,b) else (c,a,b)
  else
    if a < c then (b,a,c) else if b < c then (b,c,a) else (c,b,a)

omit [Fintype X] [Nonempty X] in
lemma arrange_win (u : X × X × X) (f : X → X) :
    success u f = win (arrange u) f := by
  obtain ⟨a,b,c⟩ := u
  unfold success arrange win
  split_ifs <;> grind

omit [Fintype X] [Nonempty X] in
lemma in_order (l : List X) (h : l.Nodup) : l.Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      have hh : a ≠ x := by rintro rfl; contradiction
      simp [List.idxOf_cons_ne _ hh]
    · apply (ih ht).imp_of_mem
      intro x y hx hy hxy
      have h1 : a ≠ x := fun he => ha (he.symm ▸ hx)
      have h2 : a ≠ y := fun he => ha (he.symm ▸ hy)
      rw [List.idxOf_cons_ne _ h1, List.idxOf_cons_ne _ h2]
      exact Nat.succ_lt_succ hxy

/-- Uniform average over all functions. Width is at most 2^s. -/
theorem triple_bound (step : X → M → X → M) (l : List X) (hl : l.Nodup)
    (z : M) (out : M → X × X × X) (s : ℕ) (width : Fintype.card M ≤ 2 ^ s) :
    (𝔼 f : X → X, success (out (run step l z f)) f) ≤
    1 / (Fintype.card X : ℝ) + (l.length : ℝ)^2 *
      min (l.length : ℝ) (s + 3) / (Fintype.card X : ℝ)^2 := by
  have hi := in_order l hl
  -- Order labels by query time, breaking ties between unqueried labels.
  let rank := fun x : X => toLex (l.idxOf x, x)
  have inj : Function.Injective rank := by
    intro a b he
    exact congrArg (fun p => (ofLex p).2) he
  let ord := LinearOrder.lift' rank inj
  have sorted : l.Pairwise (@LT.lt X ord.toLT) := by
    apply hi.imp
    intro x y hxy
    exact Prod.Lex.left _ _ hxy
  have res := ordered_bound step l sorted z (fun m => arrange (out m)) s width
  simp_rw [← arrange_win] at res
  convert res using 1
  congr 2
  exact Subsingleton.elim _ _


/-- Fixing the coins allows the schedule and the entire program to depend
on them, with a common length and width. The function is independently uniform. -/
theorem randomized_bound {C : Type} [Fintype C] [Nonempty C]
    (step : C → X → M → X → M) (l : C → List X) (hl : ∀ c, (l c).Nodup)
    (T : ℕ) (ht : ∀ c, (l c).length = T) (z : C → M) (out : C → M → X × X × X)
    (s : ℕ) (width : Fintype.card M ≤ 2 ^ s) :
    (𝔼 c : C, 𝔼 f : X → X, success (out c (run (step c) (l c) (z c) f)) f) ≤
    1 / (Fintype.card X : ℝ) + (T : ℝ)^2 *
      min (T : ℝ) (s + 3) / (Fintype.card X : ℝ)^2 := by
  apply expect_le univ_nonempty
  intro c _
  simpa only [ht c] using triple_bound (step c) (l c) (hl c) (z c) (out c) s width


/-- Both regimes of c/0007, as exact integer inequalities. -/
theorem half_success (step : X → M → X → M) (l : List X) (hl : l.Nodup)
    (z : M) (out : M → X × X × X) (s : ℕ) (width : Fintype.card M ≤ 2 ^ s)
    (hn : 4 ≤ Fintype.card X)
    (ok : 1/2 ≤ 𝔼 f : X → X, success (out (run step l z f)) f) :
    Fintype.card X ^ 2 ≤ 4 * l.length ^ 3 ∧
    Fintype.card X ^ 2 ≤ 4 * l.length ^ 2 * (s + 3) := by
  have h := ok.trans (triple_bound step l hl z out s width)
  have hh : 1 / (Fintype.card X : ℝ) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have h1 : (1:ℝ) / 4 ≤ (l.length : ℝ)^2 *
      min (l.length : ℝ) (s + 3) / (Fintype.card X : ℝ)^2 := by linarith
  have hs := (le_div_iff₀ (by positivity)).mp h1
  have main : Fintype.card X ^ 2 ≤ 4 * l.length ^ 2 * min l.length (s+3) := by
    have aux : (Fintype.card X : ℝ)^2 ≤
        4 * (l.length : ℝ)^2 * min (l.length : ℝ) (s+3) := by linarith
    exact_mod_cast aux
  constructor
  · rw [pow_succ l.length 2, ← mul_assoc]
    exact main.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  · exact main.trans (Nat.mul_le_mul_left _ (min_le_right _ _))

#print axioms ReadOnce.triple_bound
#print axioms ReadOnce.randomized_bound
#print axioms ReadOnce.half_success
end ReadOnce
