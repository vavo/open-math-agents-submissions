import Sparse
open Finset
namespace OMA.S_mse_1022617

def Scales := ∀ d B : ℕ, ∃ M N : ℕ, 3 ≤ M ∧ 2*M^d+B+B < N ∧
    Nat.nth Nat.Prime N ≤ M*N

theorem slow (sc : Scales) (r B : ℕ) :
    ∃ i, B < i ∧ val (row (r+1)) i + B < i := by
  obtain ⟨d,h⟩ := sparse r 1
  obtain ⟨M,N,m,b,p⟩ := sc d B
  have count := h M N m (by omega) p
  rw [pow_one] at count
  by_contra! l
  have sub : Ico (M^d+B+1) N ⊆ high (row (r+1)) N (M^d) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_Ico.mp hi
    have := l i (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr v,by omega⟩
  have ub := card_le_card sub
  rw [Nat.card_Ico] at ub
  have := Nat.mul_le_mul_left ((high (row (r+1)) N (M^d)).card+1) m
  omega
#print axioms slow
end OMA.S_mse_1022617
