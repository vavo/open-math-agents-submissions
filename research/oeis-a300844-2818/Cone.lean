import Shared
import Mathlib.Tactic.LinearCombination
namespace Shared

theorem split (x y z t s p q : ℤ)
    (a : t^2=144*x^2+441*y^2+784*z^2)
    (b : s^2=144*x^2+505*y^2+720*z^2)
    (h : q*(s-t)=p*(y-z)) (ne : y ≠ z) :
    2*p*q*t=(64*q^2-p^2)*y+(64*q^2+p^2)*z := by
  have l : p*(s+t)=64*q*(y+z) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination q*b - q*a - (s+t)*h
  linear_combination q*l - p*h

theorem cone (x y z t a b d : ℤ)
    (h : t^2=144*x^2+441*y^2+784*z^2) (l : d*t=a*y+b*z) :
    144*d^2*x^2=(a^2-441*d^2)*y^2+2*a*b*y*z+(b^2-784*d^2)*z^2 := by
  linear_combination (d*t+a*y+b*z)*l - d^2*h

theorem discriminant (a b d : ℤ) (h : b^2-a^2=64*d^2) :
    (a*b)^2-(a^2-441*d^2)*(b^2-784*d^2)=49*d^2*(25*a^2-6480*d^2) := by
  linear_combination 441*d^2*h

theorem norm (A B C D y z : ℤ) (e : D=A*y^2+2*B*y*z+C*z^2) :
    (A*y+B*z)^2 - (B^2-A*C)*z^2=A*D := by
  linear_combination -A*e
#print axioms split
#print axioms cone
#print axioms discriminant
#print axioms norm
end Shared
