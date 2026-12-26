import Tail
import Mathlib.Tactic.Positivity

namespace Gap

def s (a : ℤ) := a^2+a+1
def D (x y : ℤ) := (x^2-y)^2+2*x*(x^2-y)+3*x^2+y+2*x+1
def F (x y : ℤ) := 8*x*y*(x^2-y)+12*x^3-24*x^2*y-12*x*y+9*y+8*y^2+19*x^2+16*x+5
def E (x y t : ℤ) := 64*y+96-(8*x+40)*t+t^2

lemma nonsquare (x y t : ℤ) : E x y t ≠ 0 := by
  intro h
  unfold E at h
  have e : (t - 4*x - 20)^2 = 16*((x+5)^2 - 6 - 4*y) := by
    linear_combination h
  have sq (a : ℤ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
    have ha : a^2 = 4*((a/2)^2+(a/2)*(a%2)) + (a%2)^2 := by
      conv => lhs; rw [show a = 2*(a/2)+a%2 by omega]
      ring
    have : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases this with he|he <;> rw [he] at ha <;> norm_num at ha <;> omega
  have div4 (a b : ℤ) (hab : a^2=4*b) : (a/2)^2=b := by
    have even : a%2=0 := by
      by_contra bad
      have ha : a^2 = 4*((a/2)^2+a/2) + 1 := by
        conv => lhs; rw [show a=2*(a/2)+1 by omega]
        ring
      omega
    rw [show a=2*(a/2) by omega] at hab
    linarith
  have e1 := div4 (t-4*x-20) (4*((x+5)^2-6-4*y)) (by linarith)
  have e2 := div4 _ _ e1
  have := sq ((t-4*x-20)/2/2)
  have := sq (x+5)
  omega

#print axioms nonsquare
end Gap
