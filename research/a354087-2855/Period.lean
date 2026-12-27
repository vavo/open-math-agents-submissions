import Block
import Mathlib.Tactic.Ring

namespace Rise
open Finset

def Beats (x y : ℕ) : Prop :=
  ∀ e < y, 0 < e → 2 ∣ e → 1 < e.gcd x → popcount (e &&& x) ≠ 1

theorem ban {x y k n a : ℕ} (step : Beats x y) (cap : 2^n ≤ y)
    (g : 1 < (2^k + 1).gcd x) (S : Finset ℕ) (ha : a ∈ S)
    (bounds : ∀ i ∈ S, 0 < i ∧ i < n)
    (mult : 2^k + 1 ∣ ∑ i ∈ S, 2^i)
    (only : ∀ i ∈ S, i ≠ a → x.testBit i = false) :
    x.testBit a = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  let e := ∑ i ∈ S, 2^i
  have pos : 0 < e := (Nat.two_pow_pos a).trans_le
    (single_le_sum (f := fun i => (2:ℕ)^i) (fun i _ => Nat.zero_le _) ha)
  have below : e < 2^n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    exact Bool.eq_false_iff.mpr fun b => hi.not_gt (bounds i ((bit_of_mask _ _).mp b)).2
  have even : 2 ∣ e :=
    dvd_sum fun i hi => dvd_pow_self 2 (bounds i hi).1.ne'
  have dg : (2^k+1).gcd x ∣ e.gcd x :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans mult) (Nat.gcd_dvd_right _ _)
  apply step e (below.trans_le cap) pos even
    (g.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) dg))
  apply mask_one_intersection (a := a)
  intro i
  constructor
  · rintro ⟨hi,bi⟩
    by_contra ne
    rw [only i hi ne] at bi
    contradiction
  · rintro rfl
    exact ⟨ha,on⟩

theorem period {x y k n : ℕ} (step : Beats x y) (cap : 2^n ≤ y)
    (g : 1 < (2^k + 1).gcd x) (hk : 2 ≤ k)
    (i : ℕ) (hi : 0 < i) (lt : i + k < n) :
    x.testBit i = x.testBit (i + k) := by
  have b := ban step cap g (a := i) {i,i+k} (by simp)
    (by simp; omega) (by
      rw [sum_pair (by omega : i ≠ i+k),pow_add]
      exact ⟨2^i, by ring⟩)
  have c := ban step cap g (a := i+k) {i,i+k} (by simp)
    (by simp; omega) (by
      rw [sum_pair (by omega : i ≠ i+k),pow_add]
      exact ⟨2^i, by ring⟩)
  cases u : x.testBit i <;> cases v : x.testBit (i+k)
  · rfl
  · exact Bool.noConfusion (v.symm.trans (c (by simp [u])))
  · exact Bool.noConfusion (u.symm.trans (b (by simp [v])))
  · rfl

theorem forward {x y k n : ℕ} (step : Beats x y) (cap : 2^n ≤ y)
    (g : 1 < (2^k + 1).gcd x) (hk : 2 ≤ k) (big : 3*k < n)
    (i : ℕ) (hi : 0 < i) (lt : i ≤ k) (off : x.testBit i = false) :
    x.testBit (i+1) = false := by
  have off' : x.testBit (i+k+k) = false := by
    rw [← period step cap g hk (i+k) (by omega) (by omega),
      ← period step cap g hk i hi (by omega), off]
  rw [period step cap g hk (i+1) (by omega) (by omega), show i+1+k = i+k+1 by omega]
  apply ban step cap g {i,i+k+1,i+k+k} (by simp)
  · simp; omega
  · rw [sum_insert (by simp; omega : i ∉ ({i+k+1,i+k+k} : Finset ℕ)),
      sum_pair (by omega : i+k+1 ≠ i+k+k)]
    simp only [pow_add]
    exact ⟨2^i*(2^k+1), by ring⟩
  · intro j hj ne
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | eq | rfl
    · exact off
    · contradiction
    · exact off'

theorem solid {x y k n : ℕ} (step : Beats x y) (cap : 2^n ≤ y)
    (g : 1 < (2^k + 1).gcd x) (hk : 2 ≤ k) (big : 3*k < n) :
    ∀ i, 0 < i → i < n → x.testBit i = x.testBit 1 := by
  have run : ∀ a b, 0 < a → a ≤ b → b ≤ k+1 →
      x.testBit a = false → x.testBit b = false := by
    intro a b ha ab
    induction b, ab using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      intro hi off
      exact forward step cap g hk big j (by omega) (by omega) (ih (by omega) off)
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hn
    by_cases small : i ≤ k
    · have rev := run i (1+k) hi (by omega) (by omega)
      rw [← period step cap g hk 1 (by omega) (by omega)] at rev
      have fwd := run 1 i (by omega) hi (by omega)
      cases a : x.testBit i <;> cases b : x.testBit 1 <;> simp_all
    · rw [show i = i-k+k by omega, ← period step cap g hk (i-k) (by omega) (by omega)]
      exact ih _ (by omega) (by omega) (by omega)

#print axioms solid
end Rise
