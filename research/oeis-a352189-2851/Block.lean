import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.Pairwise

/-!
# OEIS A352189: Primes as the record entry times of a greedy sequence

Source: https://oeis.org/A352189

In A352187 start with 1 and 2. A new term must share a prime
factor with the last term and be coprime to the second-last term.
The coprimality condition is dropped if it would exclude every
otherwise eligible term. Choose the least eligible term.
A352188 records the first occurrence index of each positive integer,
using -1 for an absent integer. The conjecture says the record high
values of A352188 occur exactly at 1 and the primes.
-/

namespace OMA.S_oeis_a352189

def Eligible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i < n + 2, a i ≠ m) ∧ 1 < m.gcd (a (n + 1))

def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ ∀ n : ℕ,
    let hasCoprime := ∃ m : ℕ, Eligible a n m ∧ m.Coprime (a n)
    IsLeast {m : ℕ | Eligible a n m ∧ (hasCoprime → m.Coprime (a n))}
      (a (n + 2))

def SetsRecord (a : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ i : ℕ, a i = m ∧
    ∀ k : ℕ, 0 < k → k < m → ∀ j : ℕ, a j = k → j < i

variable {a : ℕ → ℕ} {r k i : ℕ}

theorem block (g : Greedy a) (hr : 1 < r) (hk : 0 < k)
    (hx : r ∣ a (i+1)) (large : r*k < a (i+2))
    (missing : ∀ j < i+2, a j ≠ r*k) :
    ¬ (r*k).Coprime (a i) ∧ (a (i+2)).Coprime (a i) := by
  have step := g.2.2 i
  have pos := Nat.mul_pos (Nat.zero_lt_of_lt hr) hk
  have cand : Eligible a i (r*k) := ⟨pos, missing, lt_of_lt_of_le hr
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd (dvd_mul_right r k) hx))⟩
  have need : ∃ m, Eligible a i m ∧ m.Coprime (a i) := by
    by_contra h
    exact (Nat.not_le_of_gt large) (step.2 ⟨cand, fun h' => (h h').elim⟩)
  exact ⟨fun h => (Nat.not_le_of_gt large) (step.2 ⟨cand, fun _ => h⟩), step.1.2 need⟩

theorem pack (hk : 0 < k) (L : List ℕ)
    (pw : L.Pairwise fun i j => (a i).Coprime (a j))
    (conflict : ∀ i ∈ L, ¬ k.Coprime (a i)) :
    ∃ d, d ∣ k ∧ (∀ z : ℕ, (∀ i ∈ L, z.Coprime (a i)) → z.Coprime d) ∧
      (L.map fun i => max k.minFac (a i).minFac).prod ≤ d := by
  induction L with
  | nil => exact ⟨1,one_dvd _,fun z _ => Nat.coprime_one_right _,le_rfl⟩
  | cons i L ih =>
    obtain ⟨hi, ht⟩ := List.pairwise_cons.mp pw
    obtain ⟨d,dk,inheritD,lower⟩ := ih ht fun j hj => conflict j (List.mem_cons_of_mem _ hj)
    have hne : k.gcd (a i) ≠ 1 := conflict i (by simp)
    have hp := Nat.gcd_pos_of_pos_left (a i) hk
    have h2 : 2 ≤ k.gcd (a i) := by omega
    have dl := Nat.gcd_dvd_left k (a i)
    have dr := Nat.gcd_dvd_right k (a i)
    refine ⟨k.gcd (a i)*d, ((inheritD _ hi).of_dvd_left dr).mul_dvd_of_dvd_of_dvd dl dk, ?_, ?_⟩
    · intro z hz
      exact ((hz i (by simp)).of_dvd_right dr).mul_right
        (inheritD z fun j hj => hz j (List.mem_cons_of_mem _ hj))
    · rw [List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul (max_le (Nat.minFac_le_of_dvd h2 dl) (Nat.minFac_le_of_dvd h2 dr)) lower

theorem forced (g : Greedy a) (hr : 1 < r) (hk : 0 < k) (N : ℕ) (L : List ℕ)
    (pw : L.Pairwise fun i j => (a i).Coprime (a j))
    (edges : ∀ i ∈ L, i+2 ≤ N ∧ r ∣ a (i+1) ∧ r*k < a (i+2) ∧ r.Coprime (a i))
    (many : k < (L.map fun i => max k.minFac (a i).minFac).prod) :
    ∃ j < N, a j = r*k := by
  by_contra h
  have conflict : ∀ i ∈ L, ¬ k.Coprime (a i) := by
    intro i hi ck
    obtain ⟨t,x,y,cr⟩ := edges i hi
    exact (block g hr hk x y (fun j hj e => h ⟨j,lt_of_lt_of_le hj t,e⟩)).1 (cr.mul_left ck)
  obtain ⟨d,dk,_,hd⟩ := pack hk L pw conflict
  exact (Nat.not_le_of_gt many) (hd.trans (Nat.le_of_dvd hk dk))

#print axioms forced
end OMA.S_oeis_a352189
