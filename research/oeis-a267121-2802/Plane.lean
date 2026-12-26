import Twist
namespace ProductTwist

def represented (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ n = x^2 + y^2 + z^2 + w^2 ∧
    IsSquare (x*y*z*(x + 9*y + 11*z + 10*w))

theorem exact_pair {x y z w : ℕ} (hx : 0 < x) (hy : 0 < y) :
    IsSquare (x*y*z*(x+9*y+11*z+10*w)) ↔
      ∃ q a b : ℕ, Squarefree q ∧ x*y = q*a^2 ∧ z*(x+9*y+11*z+10*w) = q*b^2 := by
  rw [mul_assoc (x*y) z]
  exact common (Nat.mul_pos hx hy)

/-- The twist six plane with x:z = 3:2 and h:y = 24:1. -/
theorem plane {n u b : ℕ} (hu : 0 < u) (hw : u ≤ 6*b)
    (he : n + 4*u*b = 15*u^2 + 52*b^2) : represented n := by
  let w := 6*b-u
  have h : w+u = 6*b := Nat.sub_add_cancel hw
  refine ⟨3*u,u+4*b,2*u,w,Nat.mul_pos (by decide) hu,?_,?_⟩
  · have hw2 : w^2 + 2*w*u + u^2 = (6*b)^2 := by rw [← h]; ring
    have hw1 : 2*(w+u)*u = 2*(6*b)*u := by rw [h]
    ring_nf at he hw2 hw1 ⊢
    omega
  · have hh : 3*u + 9*(u+4*b) + 11*(2*u) + 10*w = 24*(u+4*b) := by omega
    rw [hh]
    exact ⟨12*u*(u+4*b), by ring⟩

example : represented 543 := plane (u:=5) (b:=2) (by decide) (by decide) (by decide)
example : represented 125855 := plane (u:=17) (b:=49) (by decide) (by decide) (by decide)

end ProductTwist
