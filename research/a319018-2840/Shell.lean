import Rim
open OMA.S_oeis_a319018 OMA.R_oeis_a319018_R1
namespace Barrier
variable {d : ℕ}

def fringe (D x y : ℤ) :=
  2*D-8 ≤ |x| ∨ 2*D-8 ≤ |y| ∨ 3*D-1 ≤ |x|+|y|

lemma diagBlock (A : Inputs d) (x y : ℤ)
    (eq : |x|+|y|=3*(d:ℤ)) (hx : |x| ≤ 2*(d:ℤ)-7) (hy : |y| ≤ 2*(d:ℤ)-7) :
    blocked d x y := by
  have aux {s t : ℤ} (h : blocked d |s| t) : blocked d s t := by
    rcases le_total 0 s with j|j
    · rwa [abs_of_nonneg j] at h
    rw [abs_of_nonpos j] at h
    exact unflip h
  apply aux
  apply swapped
  apply aux
  exact ⟨_,A.outer (|y|-1) (|x|-2) (by omega) (by omega) (by omega),
    by simp only [knightNeighbors]; omega⟩

def initial (d : ℕ) :=
  ∀ x y, birth d x y → 2*(d:ℤ) ≤ |x| ∨ 2*(d:ℤ) ≤ |y|

lemma evenFringe (A : Inputs d) (I : initial d)
    (r : ℕ) (x y : ℤ) (b : birth (d+2*r) x y)
    (hx : |x| ≤ 2*(d:ℤ)-7) (hy : |y| ≤ 2*(d:ℤ)-7) :
    3*(d:ℤ)+2 ≤ |x|+|y| := by
  have e : d%2=0 := by have := A.div8; omega
  have s : ∀ u v, birth d u v → ¬core d u v := by
    intro u v h; have := I u v h; unfold core; omega
  have n := sealedCore e s (allBlock A) r x y b
  unfold core at n
  have pe := parity _ b.1 b.2
  have hp : (|x|+|y|)%2=0 := by rw [←Int.natCast_natAbs,←Int.natCast_natAbs]; omega
  by_contra hf
  by_cases z : r=0
  · subst r; have := I x y b; omega
  exact old (by omega) b (diagBlock A x y (by omega) hx hy)

theorem confined (A : Inputs d) (I : initial d)
    (n : ℕ) (x y : ℤ) (b : birth (d+n) x y) : fringe d x y := by
  unfold fringe
  rcases show ∃ r, n=2*r ∨ n=2*r+1 from ⟨n/2,by omega⟩ with ⟨r,h|h⟩
  · subst n; have := evenFringe A I r x y b; omega
  subst n
  obtain ⟨⟨u,v⟩,m,hk,_⟩ := predecessor (d+2*r) b.1 b.2
  have := step hk
  have := evenFringe A I r u v m
  omega

def recent (d n : ℕ) : Set Cell := onCells (d+n+1) \ onCells d

theorem restart (A : Inputs d) (I : initial d) (n : ℕ) (p : Cell) :
    p ∈ recent d (n+1) ↔ p ∈ recent d n ∨
      (fringe d p.1 p.2 ∧ p ∉ onCells d ∧ ¬blocked d p.1 p.2 ∧
        ∃! q, q ∈ recent d n ∧ knightNeighbors p q) := by
  constructor
  · intro h
    by_cases e : p ∈ onCells (d+n+1)
    · exact .inl ⟨e,h.2⟩
    have b : birth (d+(n+1)) p.1 p.2 := ⟨h.1,e⟩
    have f := old (d:=d) (by omega) b
    obtain ⟨q,hq,kn,uniq⟩ := predecessor (d+n) h.1 e
    exact .inr ⟨confined A I _ _ _ b,h.2,f,q,⟨⟨hq.1,fun w => f ⟨q,w,kn⟩⟩,kn⟩,
      fun r hr => uniq r hr.1.1 hr.2⟩
  · rintro (h|⟨_,z,f,q,⟨m,k⟩,u⟩)
    · exact ⟨carry _ h.1,h.2⟩
    refine ⟨(update (d+n) p).mpr (.inr ⟨q,⟨m.1,k⟩,?_⟩),z⟩
    exact fun r hr => u r ⟨⟨hr.1,fun w => f ⟨r,w,hr.2⟩⟩,hr.2⟩
end Barrier
#print axioms Barrier.restart
