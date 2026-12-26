import Pair
namespace Trial
open OMA.S_oeis_a233592 Sykora
theorem no_echo {k i : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ j ≥ i+3, b k (j+p)=b k j)
    (late : b k (i+2)<b k (i+3)) :
    b k i*(atDigit k i).u ≠ 2*(atDigit k i).v := by
  intro eq
  apply avoid (i:=i+1) hk hs per late (b k (i+1)) (digit_pos hk hs _)
  rw [atDigit]
  simp only [step]
  linear_combination -b k (i+1)*b k i*eq
#print axioms no_echo
end Trial
