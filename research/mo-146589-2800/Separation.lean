import Actual
import Bound
namespace Gap
open ArithmeticFunction

theorem gap {x y t : ℤ} (hx : 32 ≤ x) (hy : 0 ≤ y) (eq : F x y = t * D x y) :
    x^4 ≤ 4096 * (x+y)^3 := by
  have xp : 0 < x := by omega
  have xs : 1 ≤ x^2 := by nlinarith
  by_cases small : 4*y ≤ x^2
  · have h := envelope hx hy (by omega) eq
    have hd : x^4 ≤ 2 * D x y := by
      unfold D
      have h1 := mul_nonneg (show 0 ≤ x^2-4*y by omega) (show 0 ≤ x^2 by positivity)
      have h2 := mul_nonneg xp.le (show 0 ≤ x^2-y by omega)
      nlinarith only [h1,h2,xp,hy,xs,sq_nonneg y]
    apply le_of_mul_le_mul_left _ (show 0 < x^4 by positivity)
    have h' := mul_nonneg (show 0 ≤ 2 * D x y - x^4 by omega)
      (show 0 ≤ 2 * D x y + x^4 by nlinarith only [hd, show 0 < x^4 by positivity])
    linarith only [h,h']
  · have h1 : x^2 ≤ 4*(x+y) := by omega
    have h2 := pow_le_pow_left₀ (sq_nonneg x) h1 3
    have h3 := mul_le_mul_of_nonneg_right xs (show 0 ≤ x^4 by positivity)
    linarith only [h2,h3,show 0 ≤ (x+y)^3 by positivity]

theorem separate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p ≠ q)
    (h : (p^2*q^2)*Nat.totient (p^2*q^2) ≡ 2 [MOD sigma 1 (p^2*q^2)])
    {x d : ℤ} (hx : 32 ≤ x) (lp : (p:ℤ) = x-d) (lq : (q:ℤ) = x+d) :
    x^4 ≤ 4096*(x+d^2)^3 := by
  obtain ⟨k,hk⟩ := Actual.equation hp hq neq h
  rw [lp,lq] at hk
  apply gap (t := k-((x-d-1)^2*(x+d-1)^2+2*x-8)) hx (sq_nonneg d)
  unfold F D
  linear_combination hk
#print axioms separate
end Gap
