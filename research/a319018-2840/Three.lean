import Rim
open OMA.S_oeis_a319018 OMA.R_oeis_a319018_R1
namespace Barrier

theorem three {d : ℕ} (A : Inputs d)
    (start : ∀ x y, birth d x y → ¬core d x y)
    {x y : ℤ} (hy : 0 < y) (hx : y < x) (h : x+y ≤ 2*(d:ℤ))
    (hb : birth (2*d) x y) :
    (x=2*(d:ℤ)-2 ∧ y=2) ∨ (x=2*(d:ℤ)-6 ∧ (y=2 ∨ y=6)) := by
  have hsz := A.size
  have he := A.div8
  have p := parity _ hb.1 hb.2
  have s := sealedCore (by omega : d%2=0) start (allBlock A) (d/2)
  rw [show d+2*(d/2)=2*d by omega] at s
  have no := s x y hb
  unfold core at no
  rw [abs_of_pos hy,abs_of_pos (hy.trans hx)] at no
  have free := old (by omega : d<2*d) hb
  by_contra bad
  apply free
  rcases show (x=2*(d:ℤ)-1 ∧ y=1) ∨ (x=2*(d:ℤ)-3 ∧ (y=1 ∨ y=3)) ∨
      (x=2*(d:ℤ)-4 ∧ (y=2 ∨ y=4)) ∨
      (x=2*(d:ℤ)-5 ∧ (y=1 ∨ y=3 ∨ y=5)) ∨ (x=2*(d:ℤ)-6 ∧ y=4)
      by omega with u|u|u|u|u
  · exact ⟨_,A.col2 3 (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  · exact ⟨_,A.col2 (y+2) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  · exact ⟨_,A.col6 3 (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  · by_cases z : y=3
    · exact ⟨_,A.col6 5 (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
    exact ⟨_,A.col6 3 (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  · exact ⟨_,A.col7 2 (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩

end Barrier
#print axioms Barrier.three

namespace Barrier
theorem twoSites {d : ℕ} (A : Inputs d)
    (start : ∀ x y, birth d x y → ¬core d x y)
    (h₁ : (2*(d:ℤ),3) ∈ onCells (d+d/2))
    (h₂ : (2*(d:ℤ)-7,4) ∈ onCells (d+d/2))
    {x y : ℤ} (hy : 0 < y) (hx : y < x) (h : x+y ≤ 2*(d:ℤ))
    (hl : (x,y) ∈ onCells (2*d+1)) : (x,y) ∈ onCells (2*d) := by
  by_contra ho
  have hb : birth (2*d) x y := ⟨hl,ho⟩
  have := A.size
  apply old (by omega : d+d/2<2*d) hb
  rcases three A start hy hx h hb with e|e
  · exact ⟨_,h₁,by simp only [knightNeighbors];omega⟩
  exact ⟨_,h₂,by simp only [knightNeighbors];omega⟩
end Barrier
#print axioms Barrier.twoSites
