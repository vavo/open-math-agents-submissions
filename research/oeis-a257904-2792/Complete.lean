import Mass
open OMA.S_oeis_a257904 Finset
namespace Mass
noncomputable def jumps (a d : ℤ) (n : ℕ) : Finset ℤ :=
  ((range n).image (dSeq a d)).erase 0

theorem signed {a d : ℤ} (low : ∀ H : ℤ, ∃ n m : ℕ,
    H + (m : ℤ) * (m - 1) < (m : ℤ) +
      ∑ z ∈ jumps a d n, ((m:ℤ) - |z|)) :
    ∀ h : ℤ, h ≠ 0 → ∃ j, dSeq a d j = h := by
  intro h hn
  obtain ⟨n,m,hi⟩ := low |h|
  have hh := cover (jumps a d n) (notMem_erase _ _) m h hn hi
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_of_mem_erase hh)
  exact ⟨j,hj⟩
#print axioms signed
end Mass
