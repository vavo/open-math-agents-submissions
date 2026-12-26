import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push


/-!
# OEIS A394514: greatest unused number below a(n-2) sharing a factor with a(n-1)

Source: https://oeis.org/A394514
Credit: Sudharsan Rajendiran

A394514: `a(1) = 1, a(2) = 2`; for `n > 2`, `a(n)` is the greatest unused number less than
`a(n-2)` that shares a factor with `a(n-1)`, else, if no such number exists, `a(n)` is the smallest
unused number greater than `a(n-2)` that shares a factor with `a(n-1)`. The OEIS entry conjectures
that the sequence is a permutation of the positive numbers. (The reported fixed points in the first
`10^6` terms are a computational observation and are not stated.)

Conventions: numbers are positive integers and sharing a factor means `gcd > 1`. The first case uses
`Nat.findGreatest` over `m ≤ a(n-2) - 1` with the condition `0 < m`, so it returns `0` exactly when
no such number exists, in which case the second case applies. `terms k` is the list of the first
`k + 2` terms, newest first, and `a n` (offset 1) reads term `n` from it. The permutation conjecture
is `Set.BijOn a` from the indices `n ≥ 1` onto the positive integers. The definitions reproduce the
listed data (checked numerically for 80 terms).
-/

namespace OMA.S_oeis_a394514

/-- The next term after the terms `L` (newest first), with `p = a(n-2) = L[1]` and
`q = a(n-1) = L[0]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  let q := L.getD 0 0
  let p := L.getD 1 0
  let g := Nat.findGreatest (fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m q) (p - 1)
  if g ≠ 0 then g else sInf {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A394514(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a394514
-- R1 and its H1 solution as merged on upstream main. Credit to the original authors.

-- Reduction oeis-a394514.R1 of A394514: a(1) = 1, a(2) = 2; for n > 2, a(n) is the greatest unused number less than a(n-2) that shares a factor with a(n-1), else, if no s
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split `BijOn` into the parts that hold by construction and the permutation conjecture.

* `H1` (provable): `a` maps `{n ≥ 1}` into `{m ≥ 1}` and is injective there. Every new term is
  unused and at least 2. In the fallback branch, the multiples of `a(n-1) ≥ 2` above every
  earlier term make the `sInf` set nonempty.
* `H2` (open): every positive integer occurs, the OEIS permutation conjecture.
-/

namespace OMA.R_oeis_a394514_R1

open OMA.S_oeis_a394514

/-- The terms are positive and pairwise distinct. -/
def H1 : Prop := Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. -/
def H2 : Prop := Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

end OMA.R_oeis_a394514_R1

/-!
# oeis-a394514.R1.H1: the terms are positive and pairwise distinct

Invariant of `terms k`: it has no duplicates, all entries are positive, its head is at least 2 and
its length is k + 2. The next term is either the `findGreatest` value (which satisfies the
predicate when nonzero) or the infimum of a set that contains a large multiple of the head, hence
is new and at least 2. Reversed prefixes are stable, so `a` reads entries of one duplicate-free
list.
-/

namespace A394514F

open OMA.S_oeis_a394514

lemma next_spec (L : List ℕ) (hq : 2 ≤ L.getD 0 0) :
    next L ∉ L ∧ 2 ≤ next L := by
  unfold next
  simp only
  split_ifs with hg
  · have h := Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0)) rfl hg
    refine ⟨h.2.1, ?_⟩
    have h1 := h.2.2
    have h2 := Nat.gcd_le_left (L.getD 0 0) h.1
    omega
  · set q := L.getD 0 0
    set p := L.getD 1 0
    have hne : ({m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty := by
      refine ⟨q * (p + L.sum + 1), ?_, ?_, ?_⟩
      · have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro hm
        have := List.le_sum_of_mem hm
        have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [Nat.gcd_mul_right_left]; omega
    obtain ⟨hp, hL, h1⟩ := Nat.sInf_mem hne
    refine ⟨hL, ?_⟩
    have h0 : 0 < sInf {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} := by omega
    have h2 := Nat.gcd_le_left q h0
    omega

lemma inv (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 1 ≤ z) ∧ 2 ≤ (terms k).getD 0 0 ∧
    (terms k).length = k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨n1, n2⟩ := next_spec (terms k) h3
    show (next (terms k) :: terms k).Nodup ∧ (∀ z ∈ next (terms k) :: terms k, 1 ≤ z) ∧
      2 ≤ (next (terms k) :: terms k).getD 0 0 ∧ (next (terms k) :: terms k).length = k + 1 + 2
    refine ⟨List.nodup_cons.mpr ⟨n1, h1⟩, ?_, by simpa using n2, by simp [h4]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · exact h2 z hz

lemma rev_stable (k : ℕ) : ∀ j, ∀ i, i < k + 2 →
    (terms (k + j)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hi
    show (next (terms (k + j)) :: terms (k + j)).reverse.getD i 0 = _
    rw [List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, (inv _).2.2.2]; omega)]
    exact ih i hi

lemma a_eq (n M : ℕ) (h : n ≤ M) : a n = (terms M).reverse.getD (n - 1) 0 := by
  unfold a
  have := rev_stable n (M - n) (n - 1) (by omega)
  rw [Nat.add_sub_cancel' h] at this
  exact this.symm

end A394514F

open A394514F in
theorem knownInj : OMA.R_oeis_a394514_R1.H1 := by
  refine ⟨fun n hn => ?_, fun i hi j hj h => ?_⟩
  · show 1 ≤ OMA.S_oeis_a394514.a n
    rw [a_eq n n le_rfl]
    have hl := (inv n).2.2.2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega)]
    exact (inv n).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
  · simp only [Set.mem_setOf_eq] at hi hj
    rw [a_eq i (max i j) (le_max_left _ _), a_eq j (max i j) (le_max_right _ _)] at h
    have hl := (inv (max i j)).2.2.2
    have hnd := List.nodup_reverse.mpr (inv (max i j)).1
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega)] at h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega
