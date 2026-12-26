import Core
open OMA.S_oeis_a336344
namespace Half
theorem flip (n k : ℕ) (hn : 2 < n) (hk : 0 < k) (h : k < n)
    (u v : ℕ) (hu : 2*u < n) :
    (k*u = n*v+1 → cfLen n k % 2 = 1) ∧
    (n*v = k*u+1 → cfLen n k % 2 = 0) := by
  have div : n = n/k*k + n%k := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have lt := Nat.mod_lt n hk
  have step : cfLen n k = cfLen k (n%k) + 1 := by
    cases k with
    | zero => omega
    | succ k => rw [cfLen]
  by_cases sm : k ≤ 2
  · have b : k*u < n := by nlinarith
    have bound : 1 ≤ v → n ≤ n*v := fun w => by nlinarith
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [step, Nat.mod_one, cfLen]
      constructor
      · intro; rfl
      · intro hv
        rcases Nat.eq_zero_or_pos v with rfl|hp
        · simp at hv
        · have := bound hp; omega
    · constructor
      · intro hv
        rcases Nat.eq_zero_or_pos v with rfl|hp
        · simp at hv
        · have := bound hp; omega
      · intro hv
        have hodd : n%2 = 1 := by
          rcases Nat.eq_zero_or_pos v with rfl|hp
          · simp at hv
          · have := bound hp; omega
        rw [step,hodd]
        decide +kernel
  have aux (eq : k*u = n*v+1 ∨ n*v = k*u+1) :
      2*v < k ∧ n/k*v ≤ u ∧ 0 < n%k := by
    have sv : 2*v < k := by
      by_contra! bad
      have := Nat.mul_le_mul_left n bad
      rcases eq with q|q <;> nlinarith [Nat.mul_le_mul_left k hu]
    have le : n/k*v ≤ u := by
      by_contra! bad
      have l := Nat.mul_le_mul_left k bad
      have b := Nat.mul_le_mul_right v (Nat.div_mul_le_self n k)
      rcases eq with q|q <;> nlinarith
    refine ⟨sv,le,?_⟩
    by_contra! bad
    have E : n/k*k = n := by omega
    have f : k * (n/k*v) = n*v := by rw [← mul_assoc, mul_comm k, E]
    rcases eq with q|q
    · by_cases l : n/k*v = u
      · rw [l] at f; omega
      · nlinarith [Nat.mul_le_mul_left k (show n/k*v+1 ≤ u by omega)]
    · nlinarith [Nat.mul_le_mul_left k le]
  constructor <;> intro e
  · obtain ⟨sv,le,p⟩ := aux (.inl e)
    have rr : k*(u-n/k*v) = n%k*v + 1 := by
      rw [Nat.mul_sub]
      have := congrArg (· * v) div
      exact Nat.sub_eq_of_eq_add (by nlinarith)
    have := (flip k (n%k) (by omega) p lt v (u-n/k*v) sv).2 rr
    omega
  · obtain ⟨sv,le,p⟩ := aux (.inr e)
    have rr : n%k*v = k*(u-n/k*v) + 1 := by
      rw [Nat.mul_sub]
      have := congrArg (· * v) div
      have := Nat.sub_add_cancel (Nat.mul_le_mul_left k le)
      nlinarith
    have := (flip k (n%k) (by omega) p lt v (u-n/k*v) sv).1 rr
    omega
termination_by k
#print axioms flip
end Half
