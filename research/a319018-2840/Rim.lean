import Barrier
open OMA.S_oeis_a319018 OMA.R_oeis_a319018_R1
namespace Barrier
structure Inputs (d : ℕ) : Prop where
  size : 16 ≤ d
  div8 : (d:ℤ)%8 = 0
  outer : ∀ x y : ℤ, x+y = 3*(d:ℤ)-3 → x ≤ 2*(d:ℤ)-2 → y ≤ 2*(d:ℤ)-2 → (x,y) ∈ onCells d
  inner : ∀ x y : ℤ, x+y = 3*(d:ℤ)-5 → x ≤ 2*(d:ℤ)-4 → y ≤ 2*(d:ℤ)-4 → (x,y) ∈ onCells d
  col2 : ∀ y : ℤ, 0 ≤ y → y < d → y%2=1 → (2*(d:ℤ)-2,y) ∈ onCells d
  col6 : ∀ y : ℤ, 0 ≤ y → y ≤ (d:ℤ)-3 → (y%8=3 ∨ y%8=5) → (2*(d:ℤ)-6,y) ∈ onCells d
  col7 : ∀ y : ℤ, 0 ≤ y → y ≤ (d:ℤ)-2 → y%4=2 → (2*(d:ℤ)-7,y) ∈ onCells d
  col9 : ∀ y : ℤ, 0 ≤ y → y ≤ (d:ℤ)-2 → y%4=2 → (2*(d:ℤ)-9,y) ∈ onCells d
  col11 : ∀ y : ℤ, 0 ≤ y → y ≤ (d:ℤ)-4 → y%8=4 → (2*(d:ℤ)-11,y) ∈ onCells d

variable {d : ℕ}
lemma axisStrip (A : Inputs d) (x y : ℤ)
    (lo : 2*(d:ℤ)-10 ≤ x) (hi : x ≤ 2*(d:ℤ)-7) (hy : 0 ≤ y) (h : y ≤ d)
    (par : (x+y)%2=0) : blocked d x y := by
  have := A.div8
  have := A.size
  rcases show x=2*(d:ℤ)-7 ∨ x=2*(d:ℤ)-8 ∨ x=2*(d:ℤ)-9 ∨ x=2*(d:ℤ)-10 by omega with a|a|a|a
  · by_cases t : y%8=1 ∨ y%8=3
    · exact ⟨_,A.col6 (y+2) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
    · exact ⟨_,A.col6 (y-2) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  · by_cases t : y%4=0
    · by_cases z : y=0
      · exact ⟨_,A.col7 2 (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
      · exact ⟨_,A.col7 (y-2) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
    · by_cases z : y%8=2
      · exact ⟨_,A.col6 (y+1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
      · exact ⟨_,A.col6 (y-1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  · by_cases t : y%4=1
    · exact ⟨_,A.col7 (y+1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
    · exact ⟨_,A.col7 (y-1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  · by_cases t : y%4=0
    · by_cases z : y=0
      · exact ⟨_,A.col9 2 (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
      · exact ⟨_,A.col9 (y-2) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
    · by_cases z : y%8=2
      · exact ⟨_,A.col11 (y+2) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
      · exact ⟨_,A.col11 (y-2) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
end Barrier

namespace Barrier
variable {d : ℕ}
lemma sectorBlock (A : Inputs d) (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x)
    (hc : core d x y) (hr : rim d x y) (p : (x+y)%2=0) : blocked d x y := by
  unfold core at hc
  have he : (d:ℤ)%2=0 := by have := A.div8; omega
  unfold rim at hr
  rw [abs_of_nonneg hy,abs_of_nonneg (hy.trans hx)] at hc hr
  by_cases h : 3*(d:ℤ)-6 ≤ x+y
  · rcases show x+y=3*(d:ℤ)-2 ∨ x+y=3*(d:ℤ)-4 ∨ x+y=3*(d:ℤ)-6 by omega with e|e|e
    · exact ⟨_,A.outer (x-2) (y+1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
    · exact ⟨_,A.outer (x+2) (y-1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
    · exact ⟨_,A.outer (x+2) (y+1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩
  by_cases b : y ≤ d
  · exact axisStrip A x y (by omega) (by omega) hy b p
  exact ⟨_,A.inner (x+2) (y+1) (by omega) (by omega) (by omega),by simp only [knightNeighbors];omega⟩

lemma swapped {x y : ℤ} (h : blocked d y x) : blocked d x y := by
  obtain ⟨⟨u,v⟩,m,e⟩ := h
  exact ⟨(v,u),(swap _ _ _).mpr m,by simp only [knightNeighbors] at *;tauto⟩

lemma unflip {x y : ℤ} (h : blocked d (-x) y) : blocked d x y := by
  obtain ⟨⟨u,v⟩,m,e⟩ := h
  exact ⟨(-u,v),(OMA.R_oeis_a319018_R1.flip _ _ _).mpr m,by simp only [knightNeighbors] at *;omega⟩

lemma allBlock (A : Inputs d) (x y : ℤ) (hc : core d x y) (hr : rim d x y)
    (p : (x+y)%2=0) : blocked d x y := by
  have ha : (|x|+|y|)%2=0 := by rw [←Int.natCast_natAbs,←Int.natCast_natAbs];omega
  have b : blocked d |x| |y| := by
    unfold core at hc
    unfold rim at hr
    rcases le_total |y| |x| with h|h
    · apply sectorBlock A _ _ (abs_nonneg y) h _ _ ha
      · unfold core; rw [abs_abs,abs_abs];exact hc
      · unfold rim;rw [abs_abs,abs_abs];exact hr
    · apply swapped
      apply sectorBlock A _ _ (abs_nonneg x) h
      · unfold core;rw [abs_abs,abs_abs];omega
      · unfold rim;rw [abs_abs,abs_abs];omega
      · omega
  have aux {s t : ℤ} (h : blocked d |s| t) : blocked d s t := by
    rcases le_total 0 s with j|j
    · rwa [abs_of_nonneg j] at h
    rw [abs_of_nonpos j] at h
    exact unflip h
  exact swapped (aux (swapped (aux b)))
end Barrier
#print axioms Barrier.allBlock
