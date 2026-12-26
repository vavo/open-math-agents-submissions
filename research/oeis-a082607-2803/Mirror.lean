import Ray

namespace Ray

/-- At a middle record the largest earlier neighbor is the preceding
record. Reflecting any smaller root would leave an unused neighbor. -/
theorem mirror {a : ℕ → ℕ} (ha : Walk a) {i s : ℕ}
    (record : ∀ j ≤ i, a j ≤ a i)
    (up : a i < a (i+1)) (again : a (i+1) < a (i+2))
    (edge : a i*a (i+1) = s^2+1) :
    a (i+2) + 4*s = 4*a (i+1) + a i := by
  let x := a i
  let y := a (i+1)
  change x*y = s^2+1 at edge
  change x < y at up
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at edge;omega)
  have sy : s < y := by
    by_contra! h
    nlinarith only [edge,show 0 < y by omega,Nat.mul_le_mul_right y up,Nat.pow_le_pow_left h 2]
  let c := x+y-2*s
  let r := y-s
  have hr : r+s=y := Nat.sub_add_cancel sy.le
  have he : (x+y)*y = 2*s*y+(r^2+1) := by rw [← hr] at edge ⊢; nlinarith only [edge]
  have hy : 0 < y := by omega
  have hxy : 2*s < x+y := by
    by_contra! hn
    have := Nat.mul_le_mul_right y hn
    omega
  have hc : c*y = r^2+1 := by unfold c;rw [Nat.sub_mul,he];omega
  have least : ∀ d t : ℕ, d*y=t^2+1 → c ≤ d := by
    intro d t hd
    by_contra! h
    have htr : t < r := by
      by_contra! hn
      nlinarith only [hc,hd,hy,Nat.mul_le_mul_right y h, Nat.pow_le_pow_left hn 2]
    let w := d+y-2*t
    have hty : t < y := by omega
    have hid : (d+y)*y = 2*t*y+((y-t)^2+1) := by
      have e : (y-t)+t=y := Nat.sub_add_cancel hty.le
      have f : (y-t)^2+2*t*y=y^2+t^2 := by
        generalize y-t = u at e ⊢
        rw [← e];ring
      linarith only [hd,f]
    have hw : w*y=(y-t)^2+1 := by unfold w;rw [Nat.sub_mul,hid];omega
    have hxw : x < w := by
      by_contra! hn
      have hpow : s^2 < (y-t)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      have := Nat.mul_le_mul_right y hn
      omega
    have hwy : w ≤ y := by
      by_contra! hn
      nlinarith only [hw,Nat.mul_le_mul_right y hn,Nat.pow_le_pow_left (Nat.sub_le y t) 2,
        show 1 < y by omega]
    have hne : w ≠ y := by
      intro eq
      rw [eq] at hw
      by_cases ht : t = 0
      · rw [ht,Nat.sub_zero] at hw
        linarith only [hw]
      · have h1 : (y-t)+1 ≤ y := by omega
        have h2 : 1 < y := by omega
        nlinarith only [hw,h2,Nat.mul_le_mul_right (y+(y-t)) h1,Nat.zero_le (y-t)]
    have hbad : a (i+2) ≤ w := by
      apply (ha.2 (i+1)).2
      refine ⟨fun j hj => ?_,y-t,hw⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|hlt
      · exact Ne.symm hne
      · have : a j ≤ x := record j (by omega)
        omega
    change y < a (i+2) at again
    omega
  have rec' : ∀ j ≤ i+1, a j ≤ y := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · exact le_rfl
    · exact le_trans (record j (by omega)) up.le
  have h := (step ha rec' again hc least).1
  change a (i+2) = y+c+2*r at h
  change a (i+2)+4*s = 4*y+x
  omega

end Ray
