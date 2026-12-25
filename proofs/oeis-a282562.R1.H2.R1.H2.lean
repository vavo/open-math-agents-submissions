import OMAReductions.R_oeis_a282562_R1_H2_R1

-- Credit: @vavo

private lemma identity (d e k z w : ℕ) (h : d+e = 3*z+111*w) (hk : d+k = e) :
    9*z^2+666*z*w+w^2 = k*k ↔ d*e = 3080*w^2 := by
  have ha : (d+e)^2 = (3*z+111*w)^2 := by rw [h]
  have hb : (d+k)^2 = e^2 := by rw [hk]
  have hc : d*(d+k) = d*e := by rw [hk]
  constructor <;> intro he <;> nlinarith only [ha,hb,hc,he]

private lemma parity (x : ℕ) : x^2 % 2 = x % 2 := by
  rw [Nat.pow_mod]
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h <;> rw [h]

theorem OMA.solution : OMA.R_oeis_a282562_R1_H2_R1.H2 := by
  intro m
  constructor
  · rintro ⟨z,w,rfl,k,hk⟩
    have lo : 3*z+w ≤ k := by nlinarith
    have hi : k ≤ 3*z+111*w := by nlinarith
    have hh : (3*z+111*w)^2 = k^2 + 12320*w^2 := by nlinarith
    have hp := parity (3*z+111*w)
    rw [hh] at hp
    have hq := parity k
    let d := (3*z+111*w-k)/2
    let e := d+k
    have he : d+e = 3*z+111*w := by unfold e d; omega
    refine ⟨w,d,e,?_,(identity d e k z w he rfl).mp hk,?_,by omega,by omega⟩
    · rw [he, Nat.add_sub_cancel]
      ring
    · unfold d; omega
  · rintro ⟨w,d,e,rfl,hd,hl,hu,h3⟩
    let z := (d+e-111*w)/3
    have he : d+e = 3*z+111*w := by unfold z; omega
    refine ⟨z,w,?_,e-d,(identity d e (e-d) z w he (by omega)).mpr hd⟩
    rw [he, Nat.add_sub_cancel]
    ring
