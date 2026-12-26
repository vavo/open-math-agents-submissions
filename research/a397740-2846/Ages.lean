import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Skyline

def Sees (x : ℕ → ℕ) (i j t : ℕ) :=
  i < j ∧ ∀ k, i < k → k < j →
    (j - i) * x k ≤ (j - k) * x i + (k - i) * t

/-- Before the later view, every older roof bounds its trial slope. -/
lemma prior (x : ℕ → ℕ) {i a b g : ℕ} (ia : i < a) (ab : a < b)
    (vis : Sees x i b (x b - g)) (level : g ≤ x b)
    (ha : x a ≤ x i) (hb : x b ≤ x i) :
    (b-i)*(x i-x a) ≥ (a-i)*(x i-x b+g) := by
  have h := vis.2 a ia ab
  have d : b-i = (b-a)+(a-i) := by omega
  have e : x i-x b+g + (x b-g) = x i := by omega
  have f : x i-x a + x a = x i := by omega
  have E := congrArg ((a-i)*·) e
  have F := congrArg ((b-i)*·) f
  have G := congrArg (· * x i) d
  rw [Nat.mul_add] at E F
  rw [Nat.add_mul] at G
  omega

/-- A shell D ≤ age < 2D has at most 2U/g views with trial slack g,
    including its very first, where U is the height at the source. -/
lemma shell (x : ℕ → ℕ) (i D g : ℕ) (hd : 0 < D) (T : Finset ℕ)
    (ok : ∀ j ∈ T, D ≤ j-i ∧ j-i < 2*D ∧ g ≤ x j ∧ x j ≤ x i ∧
      Sees x i j (x j - g)) :
    T.card * g ≤ 2 * x i := by
  have aux : ∀ j ∈ T, (T.filter (· ≤ j)).card * g * (j-i) +
      2*D*(x i-x j) ≤ 2*x i*(j-i) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      obtain ⟨lo, age, lev, hi, vis⟩ := ok j hj
      let P := T.filter (· < j)
      have e : T.filter (· ≤ j) = insert j P := by
        ext k
        simp only [P, Finset.mem_filter, Finset.mem_insert]
        grind
      have he : j ∉ P := by simp [P]
      rw [e, Finset.card_insert_of_notMem he]
      by_cases h : P.Nonempty
      · let a := P.max' h
        have ha : a ∈ P := Finset.max'_mem _ _
        obtain ⟨hat,aj⟩ := Finset.mem_filter.mp ha
        have heq : T.filter (· ≤ a) = P := by
          ext k
          exact ⟨fun hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
            lt_of_le_of_lt (Finset.mem_filter.mp hk).2 aj⟩,
            fun hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, Finset.le_max' _ k hk⟩⟩
        have A := ih a aj hat
        rw [heq] at A
        obtain ⟨_,_,_,au,va⟩ := ok a hat
        have B := prior x va.1 aj vis lev au hi
        have C := Nat.mul_le_mul_left (2*D) B
        have L := Nat.mul_le_mul_right (j-i) A
        have small := Nat.mul_le_mul_right ((a-i)*g) age.le
        apply Nat.le_of_mul_le_mul_left _ (show 0 < a-i by omega)
        nlinarith only [L,C,small]
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
        have u := Nat.mul_le_mul_left g age.le
        have v := congrArg ((2*D)*·) (show x i-x j+x j=x i by omega)
        nlinarith only [u,v,Nat.mul_le_mul_left (2*D) lev, Nat.mul_le_mul_left (2*x i) lo]
  by_cases h : T.Nonempty
  · have A := aux _ (Finset.max'_mem T h)
    rw [Finset.filter_true_of_mem (fun j hj => Finset.le_max' T j hj)] at A
    exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) A)
      (lt_of_lt_of_le hd (ok _ (Finset.max'_mem T h)).1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
end Skyline
