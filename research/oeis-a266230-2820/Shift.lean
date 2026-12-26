import Divide
namespace Sun
variable {a b c d e f g h i j m k : ℤ}

lemma Ray.shift (r : Ray a b c d e f g h i j m k) (t : ℤ) :
    Ray (a+b*t+c*t^2+d*t^3) (b+2*c*t+3*d*t^2) (c+3*d*t) d
      (e+f*t+g*t^2) (f+2*g*t) g (h+i*t+j*t^2) (i+2*j*t) j (m+k*t) k := by
  refine ⟨r.at_point t,r.slope_at t,?_,?_,?_,?_,r.c6⟩
  · linear_combination r.c2 + 3*t*r.c3 + 6*t^2*r.c4 + 10*t^3*r.c5 + 15*t^4*r.c6
  · linear_combination r.c3 + 4*t*r.c4 + 10*t^2*r.c5 + 20*t^3*r.c6
  · linear_combination r.c4 + 5*t*r.c5 + 15*t^2*r.c6
  · linear_combination r.c5 + 6*t*r.c6

theorem gap (r : Ray a b c d e f g h i j m k) (hk : k ≠ 0) (t : ℤ) :
    3 ∣ m+k*t → 9 ∣ m+k*t := by
  intro h3
  by_contra h9
  exact hk (barrier (r.shift t) h3 h9)

theorem separation (r : Ray a b c d e f g h i j m k) (hk : k ≠ 0) (t n : ℤ) :
    m+k*t ≠ 33+126*n ∧ m+k*t ≠ -18300-25200*n := by
  have := gap r hk t
  omega
#print axioms separation
end Sun
