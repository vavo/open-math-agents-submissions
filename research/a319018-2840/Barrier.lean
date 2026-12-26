import Base
open OMA.S_oeis_a319018 OMA.R_oeis_a319018_R1

namespace Barrier

def birth (n : ℕ) (x y : ℤ) := (x,y) ∈ onCells (n+1) \ onCells n
def blocked (d : ℕ) (x y : ℤ) :=
  ∃ b ∈ onCells d, knightNeighbors (x,y) b

lemma old {d n : ℕ} {x y : ℤ} (ht : d < n) (hb : birth n x y) :
    ¬ blocked d x y := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨b,⟨_,ho⟩,_,only⟩ := predecessor n hb.1 hb.2
    rintro ⟨c,hc,hk⟩
    have h : c ∈ onCells n := by
      have key : ∀ i ≥ d, c ∈ onCells i := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => exact hc
        | succ i _ ih => exact carry i ih
      exact key n (by omega)
    exact ho ((only _ (carry _ h) hk) ▸ h)

def core (D x y : ℤ) :=
  |x| ≤ 2*D-7 ∧ |y| ≤ 2*D-7 ∧ |x|+|y| ≤ 3*D-2
def rim (D x y : ℤ) :=
  2*D-10 ≤ |x| ∨ 2*D-10 ≤ |y| ∨ 3*D-7 ≤ |x|+|y|

lemma step {x y u v : ℤ} (h : knightNeighbors (x,y) (u,v)) :
    |u| ≤ |x|+2 ∧ |v| ≤ |y|+2 ∧ |u|+|v| ≤ |x|+|y|+3 := by
  simp only [knightNeighbors] at h
  rw [←Int.natCast_natAbs,←Int.natCast_natAbs,←Int.natCast_natAbs,←Int.natCast_natAbs]
  omega

theorem sealedCore {d : ℕ} (even : d%2=0)
    (start : ∀ x y, birth d x y → ¬core d x y)
    (wall : ∀ x y, core d x y → rim d x y → (x+y)%2=0 → blocked d x y)
    (r : ℕ) : ∀ x y, birth (d+2*r) x y → ¬core d x y := by
  induction r with
  | zero => simpa using start
  | succ r ih =>
    intro x y hb hc
    rw [show d+2*(r+1)=d+2*r+1+1 by omega] at hb
    have pe := parity _ hb.1 hb.2
    have no : ¬rim d x y := fun hr => old (by omega) hb (wall x y hc hr (by omega))
    obtain ⟨⟨u,v⟩,hu,e,_⟩ := predecessor (d+2*r+1) hb.1 hb.2
    obtain ⟨⟨i,j⟩,hi,f,_⟩ := predecessor (d+2*r) hu.1 hu.2
    apply ih i j hi
    have := step e
    have := step f
    unfold rim at no
    unfold core
    omega

end Barrier
#print axioms Barrier.sealedCore
