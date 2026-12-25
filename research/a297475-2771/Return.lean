import Peel
namespace Peel
open Nat

theorem assemble {d y q D : ℕ} (h : (q*d+1).Prime)
    (hd : 0<d) (hD : D+1<q) (h₀ : 0<D) (he : D=d*y.totient) :
    ((q*d+1)*y).totient = q*D := by
  have hc : (q*d+1).Coprime y := by
    apply h.coprime_iff_not_dvd.mpr
    intro ha
    have hx := Nat.totient_dvd_of_dvd ha
    rw [Nat.totient_prime h,Nat.add_sub_cancel] at hx
    have hpos : 0<y.totient := by
      by_contra! hle
      rw [show y.totient=0 by omega,mul_zero] at he; omega
    have := Nat.le_of_dvd hpos hx
    have := Nat.le_mul_of_pos_right q hd
    have := Nat.le_mul_of_pos_left y.totient hd
    omega
  rw [Nat.totient_mul hc,Nat.totient_prime h,Nat.add_sub_cancel,he,mul_assoc]

theorem unique {d e q y z D : ℕ} (hd : 0<d) (hg : 0<e)
    (hp : (q*d+1).Prime) (hj : (q*e+1).Prime)
    (hD : D+1<q) (h₀ : 0<D) (he : D=d*y.totient)
    (hx : (q*d+1)*y=(q*e+1)*z) : d=e := by
  have hv : q*e+1 ∣ (q*d+1)*y := hx.symm ▸ dvd_mul_right _ z
  rcases hj.dvd_mul.mp hv with h|h
  · have := (hp.dvd_iff_eq hj.ne_one).mp h
    exact Nat.eq_of_mul_eq_mul_left (show 0<q by omega) (by omega)
  · have hy := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime hj,Nat.add_sub_cancel] at hy
    have hpos : 0<y.totient := by
      by_contra! hle
      rw [show y.totient=0 by omega,mul_zero] at he; omega
    have := Nat.le_of_dvd hpos hy
    have := Nat.le_mul_of_pos_right q hg
    have := Nat.le_mul_of_pos_left y.totient hd
    omega

/-- The primary bound 12u ≤ 21t−7 propagates with slack. -/
theorem carry {t u l : ℕ} (hl : 3*t ≤ l) (h : 12*u+7 ≤ 21*t) :
    12*((l+1)*u)+7 ≤ 21*(l*t) := by
  have := Nat.mul_le_mul_left (l+1) h
  nlinarith

theorem separate {k u v : ℕ} (h : 12*u+7 ≤ 21*k) (h' : 35*k < 9*v) :
    2*u < v := by omega

theorem growth {q D d t : ℕ} (hD : D+1<q) (h : D=d*t) (hd : 2 ≤ d) :
    3*t ≤ q*d := by
  have := Nat.mul_le_mul_right t hd
  have := Nat.mul_le_mul_left q hd
  omega

#print axioms assemble
#print axioms unique
#print axioms carry
#print axioms separate
end Peel
