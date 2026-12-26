import Trace
namespace Trial
open OMA.S_oeis_a233592 Sykora

theorem gap {t q z : ℤ} (ht : 0<t) (hz : 0<z) (hq : t<q)
    (eq : q*(t+(t+1)*z) = t^2*(z+2)) : False := by
  let h := q-t
  let s := t-z-h*(z+1)
  have hp : 0 < h := by unfold h; omega
  have rel : t*s = h*z := by
    unfold s h
    linear_combination -eq
  have sp : 0 < s := pos_of_mul_pos_right (rel.symm ▸ mul_pos hp hz : 0<t*s) ht.le
  have hl : h*z < t := by unfold s at sp; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ s by omega) ht.le]

theorem disc {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) :
    let a := atDigit k i
    0 < a.v^2 + a.u*a.w := by
  induction i with
  | zero => simpa [atDigit] using (show 0 < (k:ℤ) by omega)
  | succ i ih =>
    let a := atDigit k i
    have hh : 0 < a.v^2+a.u*a.w := ih
    have e : (step a (b k i)).v^2 + (step a (b k i)).u*(step a (b k i)).w =
        b k i ^ 2 * (a.v^2+a.u*a.w) := by simp only [step]; ring
    rw [atDigit]; dsimp only
    rw [show atDigit k i = a from rfl,e]
    exact mul_pos (pow_pos (digit_pos hk hs i) _) hh

theorem avoid {k i : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ j ≥ i+2, b k (j+p)=b k j)
    (late : b k (i+1)<b k (i+2)) (z : ℤ) (hz : 0<z) :
    z*(atDigit k i).w ≠ 2*b k i*(atDigit k i).v := by
  let a := atDigit k i
  let u := b k i
  let t := b k (i+1)
  let q := b k (i+2)
  intro h
  change z*a.w=2*u*a.v at h
  have pu : 0 < u := digit_pos hk hs i
  have hw : a.w ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    have hv := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
    have pd : 0 < a.v^2+a.u*a.w := disc hk hs i
    simp [he,hv] at pd
  obtain ⟨e,f⟩ := tail (i:=i+1) hk hs per
  change t*(a.w+u*(2*a.v-u*a.u))=2*(u*(u*a.u-a.v)) at e
  change q*(u^2*a.u)=t^2*(a.w+u*(2*a.v-u*a.u)) at f
  apply gap (t:=t) (q:=q) (digit_pos hk hs _) hz late
  apply mul_left_cancel₀ hw
  linear_combination (q+t^2)*e + (t+2)*f + (q*(t+1)-t^2)*h
#print axioms avoid
end Trial
