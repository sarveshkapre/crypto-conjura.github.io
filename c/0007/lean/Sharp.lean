import Proof
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting only the guesses actually made

This strengthens the fixed-schedule bound in Proof.lean by retaining the
logarithm of the alphabet size. The terminal output can select only one pair
of later positions. We charge one for each selected pair and reward a correct
guess by log N. Logarithms in this module are natural.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace ReadOnce
variable {X M : Type} [Fintype X] [Nonempty X] [LinearOrder X] [Fintype M]

def gain (U : Finset X) (d f : X → X) : ℝ :=
  ∑ v : X, if d v ∈ U then
    (if f (d v) = v then Real.log (Fintype.card X : ℝ) else 0) - 1 else 0

lemma exp_gain (U : Finset X) (d : X → X) :
    (𝔼 f : X → X, Real.exp (gain U d f)) ≤ 1 := by
  let n := (Fintype.card X : ℝ)
  have hn : 0 < n := by unfold n; positivity
  let c (x v : X) : ℝ := if d v = x ∧ x ∈ U then 1 else 0
  let h (x : X) := ∑ v, c x v
  let w (x v : X) := Real.exp (c x v * Real.log n - h x)
  have hw (x : X) : ∑ v, w x v ≤ n := by
    have h1 (v : X) : Real.exp (c x v * Real.log n) ≤ 1 + n * c x v := by
      unfold c
      split
      · rw [one_mul, Real.exp_log hn, mul_one]; linarith
      · simp
    simp only [w, Real.exp_sub, div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    apply le_trans (sum_le_sum (s := univ) (fun v _ => h1 v))
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
    change n + n * h x ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h x)) hn.le]
  have hs (f : X → X) : Real.exp (gain U d f) = ∏ x, w x (f x) := by
    unfold w
    rw [← Real.exp_sum]
    congr 1
    have h2 (v : X) :
        (if d v ∈ U then (if f (d v) = v then Real.log n else 0) - 1 else 0) =
        ∑ x, ((if f x = v then c x v * Real.log n else 0) - c x v) := by
      rw [sum_eq_single (d v)]
      · by_cases hv : d v ∈ U <;> simp [c,hv]
      · intro x _ hx
        simp [c,Ne.symm hx]
      · simp
    unfold gain
    change (∑ v, if d v ∈ U then
      (if f (d v) = v then Real.log n else 0) - 1 else 0) = _
    simp_rw [h2]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [sum_sub_distrib, h]
  simp_rw [Fintype.expect_eq_sum_div_card, hs]
  rw [← Fintype.prod_sum w, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∏ _ : X, n := prod_le_prod₀
      (fun x _ => sum_nonneg (fun v _ => (Real.exp_pos _).le)) (fun x _ => hw x)
    _ = _ := by simp [n]

lemma gain_state (U : Finset X) (D : M → X → X) (m : (X → X) → M) :
    (𝔼 f : X → X, gain U (D (m f)) f) ≤ Real.log (Fintype.card M : ℝ) := by
  let w := (Fintype.card M : ℝ)
  have : Nonempty M := ⟨m id⟩
  have hw : 0 < w := by unfold w; positivity
  let H (a : M) (f : X → X) := Real.exp (gain U (D a) f)
  have aux (f : X → X) :
      gain U (D (m f)) f ≤ Real.log w + (∑ a, H a f) / w - 1 := by
    have h := Real.add_one_le_exp (gain U (D (m f)) f - Real.log w)
    rw [Real.exp_sub, Real.exp_log hw] at h
    have h' := div_le_div_of_nonneg_right (single_le_sum (f := fun a => H a f)
      (fun a _ => (Real.exp_pos _).le) (mem_univ (m f))) hw.le
    linarith [h.trans h']
  apply le_trans (expect_le_expect (fun f _ => aux f))
  rw [expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
    Fintype.expect_const, ← expect_div, expect_sum_comm]
  have hm : (∑ a, 𝔼 f : X → X, H a f) ≤ w := by
    calc
      _ ≤ ∑ _ : M, (1:ℝ) := sum_le_sum (fun a _ => exp_gain U (D a))
      _ = w := by simp [w]
  have hdiv := (div_le_one hw).mpr hm
  change _ ≤ Real.log w
  linarith


def stake (j k : X) (U : Finset X) (a : (X → X) → X) (f : X → X) : ℝ :=
  if f j = f k then
    if a f ∈ U then (if f (a f) = f j then Real.log (Fintype.card X : ℝ) else 0) - 1
    else 0
  else 0

lemma gain_cut (j k : X) (hne : j ≠ k) (U : Finset X)
    (hj : j ∉ U) (hk : k ∉ U)
    (a : (X → X) → X) (m : (X → X) → M) (d : M → (X → X) → X)
    (splitAt : ∀ f g, a (joinAt U f g) = d (m f) g) :
    (𝔼 f, stake j k U a f) ≤ Real.log (Fintype.card M : ℝ) / (Fintype.card X : ℝ)^2 := by
  rw [freeze U, twoFresh j k]
  apply expect_le univ_nonempty
  intro g _
  let D (z : M) (v : X) := d z (Function.update (Function.update g j v) k v)
  have he (v w : X) (f : X → X) :
      stake j k U a (joinAt U f (Function.update (Function.update g j v) k w)) =
      if v = w then
        (if D (m f) v ∈ U then
          (if f (D (m f) v) = v then Real.log (Fintype.card X : ℝ) else 0) - 1 else 0)
      else 0 := by
    unfold stake
    rw [splitAt]
    by_cases h : v = w
    · subst w
      by_cases h' : D (m f) v ∈ U <;>
        simp [joinAt, hj, hk, Function.update_of_ne hne, ← show
          D (m f) v = d (m f) (Function.update (Function.update g j v) k v) from rfl, h']
    · simp [joinAt, hj, hk, Function.update_of_ne hne, h]
  simp_rw [he]
  apply le_trans _ (div_le_div_of_nonneg_right (gain_state U D m) (sq_nonneg (Fintype.card X : ℝ)))
  apply le_of_eq
  simp_rw [expect_comm (univ : Finset X) (univ : Finset (X → X))]
  rw [expect_div]
  apply expect_congr rfl
  intro f _
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_ite_eq, div_eq_mul_inv, ← sum_mul, gain]
  ring

def decode (j k : X) (u : X × X × X) : X :=
  if u.2.1 = j ∧ u.2.2 = k then u.1 else j

def bid (Q : Finset X) (o : (X → X) → X × X × X) (j k : X) (f : X → X) : ℝ :=
  if j < k then stake j k (before Q j) (fun t => decode j k (o t)) f else 0

lemma one_bid (step : X → M → X → M) (l : List X) (hl : l.Pairwise (· < ·))
    (z : M) (out : M → X × X × X)
    (j k : X) :
    (𝔼 f, bid l.toFinset (fun t => out (run step l z t)) j k f) ≤
      Real.log (Fintype.card M : ℝ) / (Fintype.card X : ℝ)^2 := by
  by_cases hjk : j < k
  · simp only [bid, ite_eq_left hjk]
    obtain ⟨b,c,hbc,hb,hc⟩ := divide l hl j
    apply gain_cut j k hjk.ne (before l.toFinset j) (by simp [before])
      (by simp [before,not_lt.mpr hjk.le]) _
      (run step b z) (fun m g => decode j k (out (run step c m g)))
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
    change decode j k (out (run step (b ++ c) z F)) = _
    have ha : run step (b ++ c) z F = run step c (run step b z F) F :=
      List.foldl_append
    rw [ha, he, hd]
  · simp only [bid, ite_eq_right hjk, expect_const_zero]
    have : Nonempty M := ⟨z⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := M))) (by positivity)



/-- Guesses cost one unit, and only the two later output positions can be charged. -/
lemma bids (Q : Finset X) (o : (X → X) → X × X × X) (f : X → X) :
    Real.log (Fintype.card X : ℝ) * (win (o f) f - guess Q (o f) f) - 1 ≤
      ∑ j ∈ Q, ∑ k ∈ Q, bid Q o j k f := by
  let u := o f
  let A := Real.log (Fintype.card X : ℝ) * (win u f - guess Q u f) - 1
  have h0 (j k : X) :
      (if u.2.1 = j then (if u.2.2 = k then A else 0) else 0) ≤ bid Q o j k f := by
    by_cases he : u.2.1 = j ∧ u.2.2 = k
    · obtain ⟨rfl,rfl⟩ := he
      simp only [ite_true]
      have de : decode u.2.1 u.2.2 (o f) = u.1 := by simp [decode,u]
      simp only [bid, stake, de, A, guess, win, before, mem_filter]
      by_cases hh : inside Q u
      · by_cases hw : u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧
            f u.1 = f u.2.1 ∧ f u.2.1 = f u.2.2
        · simp [hh,hw,hh.1]
        · rw [ite_eq_right hw, ite_eq_left hh]
          split_ifs <;> norm_num
          grind
      · rw [ite_eq_right hh, sub_self, mul_zero]
        have hn := Real.log_nonneg (show 1 ≤ (Fintype.card X : ℝ) by
          exact_mod_cast Fintype.card_pos (α := X))
        split_ifs <;> linarith
    · simp only [bid, stake, decode, show ¬ ((o f).2.1 = j ∧ (o f).2.2 = k) from he,
        before, mem_filter]
      by_cases hj : u.2.1 = j
      · simp [hj, show u.2.2 ≠ k from fun h => he ⟨hj,h⟩]
      · simp [hj]
  apply le_trans _ (sum_le_sum (s := Q) (fun j _ => sum_le_sum (s := Q) (fun k _ => h0 j k)))
  change A ≤ _
  simp only [← ite_sum_zero, sum_ite_eq]
  by_cases hj : u.2.1 ∈ Q
  · by_cases hk : u.2.2 ∈ Q
    · simp [hj,hk]
    · simp [hj,hk,A,guess,inside]
  · simp [hj,A,guess,inside]


/-- Bound with levels in query order. -/
theorem ordered_bits (step : X → M → X → M) (l : List X) (hl : l.Pairwise (· < ·))
    (z : M) (out : M → X × X × X) :
    Real.log (Fintype.card X : ℝ) * ((𝔼 f : X → X, win (out (run step l z f)) f)
      - 1 / (Fintype.card X : ℝ)) - 1 ≤
      (l.length : ℝ)^2 * Real.log (Fintype.card M : ℝ) / (Fintype.card X : ℝ)^2 := by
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
  have h := expect_le_expect (s := univ) (fun f _ => bids Q o f)
  rw [expect_sub_distrib, ← mul_expect, expect_sub_distrib, Fintype.expect_const] at h
  have hn : 0 ≤ Real.log (Fintype.card X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X))
  apply le_trans _ (le_trans h ?_)
  · refine sub_le_sub ?_ le_rfl
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (unseen Q o ho) _) hn
  simp_rw [expect_sum_comm]
  apply le_trans (sum_le_sum (fun j _ => sum_le_sum (fun k _ =>
    one_bid step l hl z out j k)))
  change (∑ _ ∈ Q, ∑ _ ∈ Q, Real.log (Fintype.card M : ℝ) / (Fintype.card X : ℝ)^2) ≤ _
  rw [sum_const, sum_const, hq, nsmul_eq_mul, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- No order restriction on the schedule or returned triple. -/
theorem bit_bound (step : X → M → X → M) (l : List X) (hl : l.Nodup)
    (z : M) (out : M → X × X × X) :
    Real.log (Fintype.card X : ℝ) * ((𝔼 f : X → X, success (out (run step l z f)) f)
      - 1 / (Fintype.card X : ℝ)) - 1 ≤
      (l.length : ℝ)^2 * Real.log (Fintype.card M : ℝ) / (Fintype.card X : ℝ)^2 := by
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
  have res := ordered_bits step l sorted z (fun m => arrange (out m))
  simp_rw [← arrange_win] at res
  convert res using 1
  congr 5
  exact Subsingleton.elim _ _

/-- The coins can control the entire program, including the schedule. -/
theorem bit_randomized {C : Type} [Fintype C] [Nonempty C]
    (step : C → X → M → X → M) (l : C → List X) (hl : ∀ c, (l c).Nodup)
    (T : ℕ) (ht : ∀ c, (l c).length = T) (z : C → M) (out : C → M → X × X × X) :
    Real.log (Fintype.card X : ℝ) * ((𝔼 c : C, 𝔼 f : X → X,
      success (out c (run (step c) (l c) (z c) f)) f) - 1 / (Fintype.card X : ℝ)) - 1 ≤
      (T : ℝ)^2 * Real.log (Fintype.card M : ℝ) / (Fintype.card X : ℝ)^2 := by
  have h := expect_le_expect (s := univ) (fun c _ =>
    bit_bound (step c) (l c) (hl c) (z c) (out c))
  simp only [expect_sub_distrib, ← mul_expect, Fintype.expect_const, ht] at h
  exact h

/-- For ln N ≥ 8 we get N² ln N ≤ 8 T² ln W, with both logarithms explicit. -/
theorem bit_half (step : X → M → X → M) (l : List X) (hl : l.Nodup)
    (z : M) (out : M → X × X × X)
    (hn : 4 ≤ Fintype.card X) (hn' : 8 ≤ Real.log (Fintype.card X : ℝ))
    (ok : 1/2 ≤ 𝔼 f : X → X, success (out (run step l z f)) f) :
    (Fintype.card X : ℝ)^2 * Real.log (Fintype.card X : ℝ) ≤
      8 * (l.length : ℝ)^2 * Real.log (Fintype.card M : ℝ) := by
  have h := bit_bound step l hl z out
  have hh : 1 / (Fintype.card X : ℝ) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hp : 1/4 ≤ (𝔼 f : X → X, success (out (run step l z f)) f) -
      1 / (Fintype.card X : ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ Real.log (Fintype.card X : ℝ) by linarith)
  have h1 : Real.log (Fintype.card X : ℝ) / 8 ≤
      (l.length : ℝ)^2 * Real.log (Fintype.card M : ℝ) / (Fintype.card X : ℝ)^2 := by
    linarith
  have h2 := (le_div_iff₀ (by positivity)).mp h1
  linarith

#print axioms ReadOnce.bit_bound
#print axioms ReadOnce.bit_randomized
#print axioms ReadOnce.bit_half
end ReadOnce
