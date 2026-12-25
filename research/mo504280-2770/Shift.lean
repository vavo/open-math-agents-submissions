import Cute
namespace Cute

/-- If four products of affine functions differ by consecutive constants
at three parameter values, their four discriminants are squares in AP. -/
theorem shift (a b c d : Fin 4 → ℤ)
    (P Q R u v w : ℤ) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (h : ∀ i : Fin 4, ∀ t, t = u ∨ t = v ∨ t = w →
      (a i*t+b i)*(c i*t+d i) = P*t^2+Q*t+R+i.val) :
    ∀ i : Fin 4, (a i*d i-b i*c i)^2 = Q^2-4*P*R-4*P*i.val := by
  intro i
  have eq (s t : ℤ) (hs : s = u ∨ s = v ∨ s = w)
      (ht : t = u ∨ t = v ∨ t = w) (hst : s ≠ t) :
      (a i*c i-P)*(s+t)+(a i*d i+b i*c i-Q)=0 := by
    apply (mul_eq_zero.mp (show (s-t)*((a i*c i-P)*(s+t)+(a i*d i+b i*c i-Q))=0 by
      linear_combination h i s hs - h i t ht)).resolve_left (sub_ne_zero.mpr hst)
  have h1 := eq u v (by simp) (by simp) huv
  have h2 := eq v w (by simp) (by simp) hvw
  have hP := (mul_eq_zero.mp (show (a i*c i-P)*(u-w)=0 by
    linear_combination h1-h2)).resolve_right (sub_ne_zero.mpr huw)
  have hQ : a i*d i+b i*c i-Q=0 := by linear_combination h1-(u+v)*hP
  have hR : b i*d i=R+i.val := by
    linear_combination h i u (by simp)-u^2*hP-u*hQ
  rw [← sub_eq_zero.mp hP,← sub_eq_zero.mp hQ]
  linear_combination -4*a i*c i*hR

#print axioms shift
end Cute
