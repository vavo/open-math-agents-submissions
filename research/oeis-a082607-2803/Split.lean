import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ray

theorem split {q c r₀ : ℕ} (hc : c*q = r₀^2+1)
    (hr : 0 < r₀) (hq : 2*r₀ < q) :
    let x := q + 2*r₀*q^2 + c*(q^2)^2
    ∃ t : ℕ, q < t ∧ t < x ∧ (∃ s : ℕ, t*x=s^2+1) ∧ ¬ ∃ z : ℕ, c*t=z^2+1 := by
  intro x
  let k := q-2*r₀
  have hk : 0 < k := by omega
  have hkq : k+2*r₀=q := by omega
  have hpc : 0 < c := Nat.pos_of_ne_zero (by intro he;rw [he,zero_mul] at hc;omega)
  let r := r₀+c*q^2
  let l := 2*r₀+c*q^2
  let b := 1+q*l
  let t := c+k*(1+2*c*q+k*l)
  have hqr : q^2 < r := by
    have := Nat.mul_le_mul_right (q^2) hpc
    unfold r
    nlinarith only [this,hr]
  have hqt : q < t := by
    have h₁ := Nat.mul_le_mul_right q hpc
    have h₂ := Nat.mul_le_mul_right (1+2*c*q+k*l) hk
    unfold t
    nlinarith only [h₁,h₂,Nat.zero_le (k*l),hpc]
  have hxb : x = q*b := by unfold x b l;ring
  have hcr : c*x=r^2+1 := by
    unfold x r
    rw [mul_add,mul_add,hc]
    ring
  have hrel : q*t = q*c+2*k*r+k^2*b := by
    unfold t b r
    calc
      _ = q*c+k*(k+2*r₀)+2*k*c*q^2+k^2*q*l := by rw [hkq];ring
      _ = _ := by ring
  have htx : t*x=(r+k*b)^2+1 := by
    calc
      _ = q*t*b := by rw [hxb]; ring
      _ = c*x + 2*r*k*b + (k*b)^2 := by rw [hrel,hxb];ring
      _ = _ := by rw [hcr];ring
  refine ⟨t,hqt,?_,⟨_,htx⟩,?_⟩
  · have hrb : r < b := by
      have hrl : r ≤ l := by unfold r l;omega
      have := Nat.mul_le_mul_right l (show 1 ≤ q by omega)
      unfold b
      omega
    have hlt : r+k*b < x := by
      rw [hxb,← hkq]
      nlinarith only [hrb, Nat.mul_le_mul_right b hr]
    by_contra! hn
    have ha := Nat.mul_le_mul_right x hn
    have hb := Nat.pow_le_pow_left hlt 2
    nlinarith only [ha,hb,htx,hrb,Nat.zero_le r,Nat.zero_le (k*b),hqr]
  · rintro ⟨z,hz⟩
    let u := q*c+r*k
    have he : (q*z)^2+q^2 = u^2+k^2 := by
      calc
        _ = q*c*(q*t) := by rw [show q*c*(q*t)=q^2*(c*t) by ring,hz];ring
        _ = (q*c)^2+2*(q*c)*k*r+k^2*(c*x) := by rw [hrel,hxb];ring
        _ = _ := by rw [hcr];unfold u;ring
    have hl : q*z < u := by
      by_contra! hn
      nlinarith only [he,Nat.pow_le_pow_left hn 2,show k<q by omega]
    have hu : q^2 < u := by unfold u;nlinarith only [hqr,Nat.mul_le_mul_left r hk,Nat.zero_le (q*c)]
    nlinarith only [he,hu,Nat.pow_le_pow_left hl 2,Nat.zero_le (q*z),Nat.zero_le (k^2),Nat.zero_le u]
end Ray
