import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# OEIS A387682: a greedy sequence alternating between sharing factors and coprimality

Source: https://oeis.org/A387682
Credit: Sudharsan Rajendiran

A387682 (offset 1): `a(1) = 1`, `a(2) = 2`, `a(3) = 4`; for `n > 3`, `a(n)` is the smallest unused
positive number that shares a factor with `a(n-1)` and `a(n-2)` if `a(n-1) > a(n-2)`, else it is
coprime to `a(n-1)` and `a(n-2)` if `a(n-1) < a(n-2)`. The entry conjectures that the sequence is a
permutation of the positive numbers. We state this conjecture.

Conventions: the earlier terms are kept as a list, newest first; sharing a factor with `x` means
`1 < gcd m x`, being coprime means `gcd m x = 1`; unused means not among the earlier terms. Since the
terms are distinct, `a(n-1) ≠ a(n-2)`, so the `else` branch is exactly the case `a(n-1) < a(n-2)`.
The set used in `sInf` is always nonempty (multiples of `a(n-1) * a(n-2)`, resp. large primes), so
the definition is the intended one. The permutation property is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`;
`a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a387682

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.getD 1 0 < l.getD 0 0 then
    sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 0 0) ∧ 1 < Nat.gcd m (l.getD 1 0)}
  else
    sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m (l.getD 0 0) = 1 ∧ Nat.gcd m (l.getD 1 0) = 1}

/-- The first `k + 3` terms of A387682, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A387682(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a387682
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0038c9e0f5aaa029bd405e8dd27c745d2fb13d8/proofs/oeis-a387682.R1.H2.lean

-- Step oeis-a387682.R1.H2: hypothesis H2 of reduction oeis-a387682.R1
-- Credit: @survexman
-- H2 := Set.InjOn a {n : ℕ | 1 ≤ n}
-- Proof: every greedy set is nonempty ((sum+1)*u*v, resp. a prime above the sum), so each new
-- term is positive and unused; the term lists stay duplicate-free and extend each other.

namespace OMA.P_oeis_a387682_R1_H2

open OMA.S_oeis_a387682

def Inv (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ x ∈ l, 0 < x) ∧ 1 ∈ l ∧ 2 ≤ l.getD 0 0 ∧ 2 ≤ l.getD 1 0

lemma le_sum {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum :=
  List.le_sum_of_mem h

lemma next_spec (l : List ℕ) (h : Inv l) : 0 < next l ∧ next l ∉ l := by
  obtain ⟨_, hpos, _, h0, h1⟩ := h
  set u := l.getD 0 0 with hu
  set v := l.getD 1 0 with hv
  unfold next
  rw [← hu, ← hv]
  split_ifs with hlt
  · have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m u ∧ 1 < Nat.gcd m v} : Set ℕ).Nonempty := by
      refine ⟨(l.sum + 1) * (u * v), ?_, ?_, ?_, ?_⟩
      · positivity
      · intro hm
        have := le_sum hm
        have : l.sum + 1 ≤ (l.sum + 1) * (u * v) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
        omega
      · rw [Nat.gcd_eq_right ((dvd_mul_right u v).mul_left _)]; omega
      · rw [Nat.gcd_eq_right ((dvd_mul_left v u).mul_left _)]; omega
    have hm := Nat.sInf_mem hne
    exact ⟨hm.1, hm.2.1⟩
  · have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m u = 1 ∧ Nat.gcd m v = 1} : Set ℕ).Nonempty := by
      obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (l.sum + u + v + 1)
      have cop : ∀ w, 0 < w → w < p → Nat.gcd p w = 1 := by
        intro w hw hwp
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr
          (fun hd => by have := Nat.le_of_dvd hw hd; omega)
      refine ⟨p, hp.pos, ?_, cop u (by omega) (by omega), cop v (by omega) (by omega)⟩
      intro hm
      have := le_sum hm
      omega
    have hm := Nat.sInf_mem hne
    exact ⟨hm.1, hm.2.1⟩

lemma inv_terms : ∀ k, Inv (terms k) ∧ (terms k).length = k + 3 := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩
  | succ k ih =>
    obtain ⟨hI, hlen⟩ := ih
    obtain ⟨hp, hn⟩ := next_spec _ hI
    obtain ⟨hnd, hpos, h1, h0, _⟩ := hI
    rw [terms]
    refine ⟨⟨List.nodup_cons.2 ⟨hn, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp
      · exact hpos x hx
    · show 2 ≤ next (terms k)
      have : next (terms k) ≠ 1 := fun h => hn (h ▸ h1)
      omega
    · exact h0
    · simp [hlen]

end OMA.P_oeis_a387682_R1_H2
