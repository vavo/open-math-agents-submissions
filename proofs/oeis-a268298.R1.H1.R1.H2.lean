import OMAReductions.R_oeis_a268298_R1_H1_R1

-- Credit: @vavo

open Finset

theorem OMA.solution : OMA.R_oeis_a268298_R1_H1_R1.H2 := by
  intro k L p m hp h3 hL hn hl
  let r := 2*m+1
  have pp := hp.pos
  have cp : p.Coprime L := hp.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd hL h).not_gt hl
  have c3 : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd (by decide : 0 < 3) h).not_gt h3)).symm
  have nz : 3^k*L*p^r ≠ 0 := by positivity
  have prod (t i : ℕ) (ht : t ∣ L) (hi : i ≤ r) :
      3^k*(L/t)*p^(r-i)*(t*p^i) = 3^k*L*p^r := by
    calc
      _ = 3^k*(L/t*t)*(p^(r-i)*p^i) := by ring
      _ = _ := by rw [Nat.div_mul_cancel ht, ← pow_add, Nat.sub_add_cancel hi]
  dsimp only
  symm
  rw [← sum_product']
  refine sum_bij (fun a _ => (3^k*(L/a.1)*p^(r-a.2), a.1*p^a.2)) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨t,i⟩ ha
    simp only [mem_product, Nat.mem_divisors, mem_range] at ha
    have ct := Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hn (dvd_trans h ha.1.1))
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨prod t i ha.1.1 (by unfold r; omega), nz⟩,
      Nat.prime_three.coprime_iff_not_dvd.mp (ct.mul_right (c3.pow_right i))⟩
  · rintro ⟨t,i⟩ ha ⟨s,j⟩ hb he
    simp only [mem_product, Nat.mem_divisors, mem_range] at ha hb
    have e : t*p^i = s*p^j := congrArg Prod.snd he
    have ht : t ∣ s := ((cp.symm.of_dvd_left ha.1.1).pow_right j).dvd_of_dvd_mul_right
      (e ▸ dvd_mul_right t (p^i))
    have hs : s ∣ t := ((cp.symm.of_dvd_left hb.1.1).pow_right i).dvd_of_dvd_mul_right
      (e.symm ▸ dvd_mul_right s (p^j))
    have := Nat.dvd_antisymm ht hs
    subst s
    have hi := Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos ha.1.1 hL) e)
    rw [hi]
  · rintro ⟨x,y⟩ ha
    obtain ⟨hxy,hy⟩ := mem_filter.mp ha
    have e : x*y = 3^k*L*p^r := (Nat.mem_divisorsAntidiagonal.mp hxy).1
    have cy := (Nat.prime_three.coprime_iff_not_dvd.mpr hy).symm
    have dy : y ∣ 3^k*(L*p^r) := by rw [← mul_assoc, ← e]; exact dvd_mul_left _ _
    obtain ⟨t,q,ht,hq,eq⟩ := Nat.dvd_mul.mp ((cy.pow_right k).dvd_of_dvd_mul_left dy)
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    change t*p^i = y at eq
    subst y
    refine ⟨(t,i), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ht,hL.ne'⟩,
      mem_range.mpr (by dsimp [r] at hi ⊢; omega)⟩, ?_⟩
    have ht0 := Nat.pos_of_dvd_of_pos ht hL
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (show 0 < t*p^i by positivity)
      ((prod t i ht hi).trans e.symm)) rfl
