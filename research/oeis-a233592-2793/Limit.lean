import Barrier
namespace Trial
open OMA.S_oeis_a233592 Sykora

theorem quartic {t q A B : ℤ} (ht : 0<t) (hq : t<q) (ha : 0<A) (hb : 0<B)
    (eq : q*(t*B+(t+1)*A) = t^2*(A+2*B)) : q ≤ B^4 := by
  obtain ⟨C,J,R,cp,cl,jp,rp,je,re,rel,er⟩ := factor ht hq ha hb eq
  have he : q*(B-C)^2 = (2*B-C)*J+2*C*(2*B-C)+R := by
    apply mul_left_cancel₀ cp.ne'
    linear_combination (B-C)^2*rel - (B-C)*(A+C)*je - (J+C)*re + er
  have p : 0 < 2*B-C := by omega
  have dj := mul_pos p jp
  have hd : 1 ≤ (B-C)^2 := by nlinarith [show 1 ≤ B-C by omega]
  calc
    q ≤ q*(B-C)^2 := le_mul_of_one_le_right (by omega) hd
    _ ≤ (2*B-C)*(J*R)+2*C*(2*B-C)+1 := by
      rw [he]
      nlinarith only [mul_nonneg (show 0 ≤ (2*B-C)*J-1 by omega) (show 0 ≤ R-1 by omega)]
    _ = (C*(2*B-C)+1)^2 := by rw [er]; ring
    _ ≤ (B^2)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hd]) _
    _ = B^4 := by ring

theorem terminal_bound {k i : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ j ≥ i+3, b k (j+p)=b k j)
    (late : b k (i+2)<b k (i+3))
    (A B : ℤ) (hb : 0<B)
    (h : A*(atDigit k (i+1)).w = 2*B*b k (i+1)*(atDigit k (i+1)).v) :
    b k (i+3) ≤ B^4 := by
  let a := atDigit k (i+1)
  let u := b k (i+1)
  let t := b k (i+2)
  let q := b k (i+3)
  have hw : 0 < a.w := (pos hk hs _).2
  have pu : 0 < u := digit_pos hk hs _
  change A*a.w = 2*B*u*a.v at h
  have hl : (u-1)*B < A := by
    have bound : (u-1)*a.w < 2*u*a.v := above hk hs i
    apply lt_of_mul_lt_mul_right _ hw.le
    nlinarith only [h,mul_lt_mul_of_pos_left bound hb]
  have ha : 0<A := lt_of_le_of_lt (mul_nonneg (by omega) hb.le) hl
  obtain ⟨e,f⟩ := tail (i:=i+2) hk hs per
  change t*(a.w+u*(2*a.v-u*a.u))=2*(u*(u*a.u-a.v)) at e
  change q*(u^2*a.u)=t^2*(a.w+u*(2*a.v-u*a.u)) at f
  have eq : q*(t*B+(t+1)*A) = t^2*(A+2*B) := by
    apply mul_left_cancel₀ hw.ne'
    linear_combination B*(q+t^2)*e + B*(t+2)*f + (q*(t+1)-t^2)*h
  exact quartic (digit_pos hk hs _) late ha hb eq
#print axioms terminal_bound
end Trial
