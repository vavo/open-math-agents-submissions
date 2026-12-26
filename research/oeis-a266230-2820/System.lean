import Mod
import Mathlib.Algebra.Field.ZMod
namespace Sun

-- Coefficients in ascending order, so x=a+bT+cT²+dT³ etc.
structure Ray (a b c d e f g h i j m k : ℤ) : Prop where
  c0 : m+a^2 = e^3+h^3
  c1 : k+2*a*b = 3*e^2*f+3*h^2*i
  c2 : b^2+2*a*c = 3*e^2*g+3*e*f^2+3*h^2*j+3*h*i^2
  c3 : 2*a*d+2*b*c = f^3+6*e*f*g+i^3+6*h*i*j
  c4 : c^2+2*b*d = 3*e*g^2+3*f^2*g+3*h*j^2+3*i^2*j
  c5 : 2*c*d = 3*f*g^2+3*i*j^2
  c6 : d^2 = g^3+j^3

variable {a b c d e f g h i j m k : ℤ}
lemma Ray.at_point (r : Ray a b c d e f g h i j m k) (t : ℤ) :
    m+k*t+(a+b*t+c*t^2+d*t^3)^2=(e+f*t+g*t^2)^3+(h+i*t+j*t^2)^3 := by
  linear_combination r.c0+t*r.c1+t^2*r.c2+t^3*r.c3+t^4*r.c4+t^5*r.c5+t^6*r.c6
lemma Ray.slope_at (r : Ray a b c d e f g h i j m k) (t : ℤ) :
    k+2*(a+b*t+c*t^2+d*t^3)*(b+2*c*t+3*d*t^2)=
      3*(e+f*t+g*t^2)^2*(f+2*g*t)+3*(h+i*t+j*t^2)^2*(i+2*j*t) := by
  linear_combination r.c1+2*t*r.c2+3*t^2*r.c3+4*t^3*r.c4+5*t^4*r.c5+6*t^5*r.c6

lemma Ray.lower (r : Ray a b c d e f g h i j m k) :
    (b:F)=0 ∧ (c:F)=0 ∧ (k:F)=0 := by
  have two : (2:F) ≠ 0 := by decide
  have three : (3:F) = 0 := by decide
  have q := congrArg (fun x : ℤ => (x:F)) r.c5
  have u := congrArg (fun x : ℤ => (x:F)) r.c4
  have v := congrArg (fun x : ℤ => (x:F)) r.c2
  have w := congrArg (fun x : ℤ => (x:F)) r.c1
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,three,zero_mul,add_zero] at q u v w
  have hc : (c:F)=0 := by
    rcases mul_eq_zero.mp q with hc|hd
    · exact (mul_eq_zero.mp hc).resolve_left two
    · simpa [hd] using u
  have hb : (b:F)=0 := by simpa [hc] using v
  exact ⟨hb,hc,by simpa [hb] using w⟩

end Sun
