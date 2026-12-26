import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Even

namespace Shared

def First (n : ℕ) := ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = n ∧
  (IsSquare x ∨ IsSquare (2*y) ∨ IsSquare z) ∧
  IsSquare ((12*x)^2+(21*y)^2+(28*z)^2)

def Second (n : ℕ) := ∃ x y z w : ℕ, 0 < w ∧ x^2 + y^2 + z^2 + w^2 = n ∧
  (IsSquare x ∨ IsSquare y ∨ IsSquare z) ∧
  IsSquare (144*x^2+505*y^2+720*z^2)

def orbit : ℕ → ℕ × ℕ
| 0 => (17,7)
| i+1 =>
  let (x,y) := orbit i
  (5374978561*x + 1502352180*(7*y+13), 2747158272*x + 5374978561*y + 767854080*13)

theorem orbit_inv (i : ℕ) :
    let (x,y) := orbit i
    64*x^2 + 724 = 5*(7*y+13)^2 ∧ x%2=1 ∧ y%2=1 ∧ i+7 ≤ y := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [orbit]
    obtain ⟨x,y,e⟩ : ∃ x y, orbit i = (x,y) := ⟨_,_,rfl⟩
    rw [e] at ih ⊢
    dsimp only at ih ⊢
    obtain ⟨h,hx,hy,hb⟩ := ih
    refine ⟨?_,by omega,by omega,by omega⟩
    nlinarith only [h]

theorem family (x y w : ℕ) (h : 64*x^2+724 = 5*(7*y+13)^2)
    (hy : y%2=1) (hw : 0<w) :
    First (x^2+y^2+1+w^2) ∧ Second (x^2+y^2+1+w^2) := by
  constructor
  · refine ⟨x,y,1,w,by ring,.inr (.inr ⟨1,rfl⟩), (63*y+65)/2,?_⟩
    have h1 : 2*((63*y+65)/2)=63*y+65 := by omega
    nlinarith only [h,congrArg (fun a : ℕ => a^2) h1]
  · refine ⟨x,y,1,w,hw,by ring,.inr (.inr ⟨1,rfl⟩), (65*y+63)/2,?_⟩
    have h1 : 2*((65*y+63)/2)=65*y+63 := by omega
    nlinarith only [h,congrArg (fun a : ℕ => a^2) h1]
#print axioms orbit_inv
#print axioms family
end Shared
