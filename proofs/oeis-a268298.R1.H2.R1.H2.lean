import OMAReductions.R_oeis_a268298_R1_H2_R1

-- Credit: @vavo

open Finset

theorem OMA.solution : OMA.R_oeis_a268298_R1_H2_R1.H2 := by
  intro k p r hp h3
  have pp := hp.pos
  have po := hp.odd_of_ne_two (by omega)
  have c3 : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd (by decide : 0 < 3) h).not_gt h3)).symm
  have prod (i : ℕ) (hi : i ≤ r) : 3^k*p^(r-i)*p^i = 3^k*p^r := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  dsimp only
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  symm
  refine sum_bij (fun i _ => (3^k*p^(r-i),p^i)) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨prod i h2,by positivity⟩,Nat.prime_three.coprime_iff_not_dvd.mp (c3.pow_right i)⟩⟩
    intro e
    have he : p^i = p^0 := congrArg Prod.snd e
    have := Nat.pow_right_injective hp.two_le he
    omega
  · intro i _ j _ e
    exact Nat.pow_right_injective hp.two_le (congrArg Prod.snd e)
  · rintro ⟨x,y⟩ ha
    obtain ⟨hne,hb⟩ := mem_erase.mp ha
    obtain ⟨hxy,hy⟩ := mem_filter.mp hb
    have e : x*y = 3^k*p^r := (Nat.mem_divisorsAntidiagonal.mp hxy).1
    change ¬ 3 ∣ y at hy
    have cy := (Nat.prime_three.coprime_iff_not_dvd.mpr hy).symm
    have dy : y ∣ 3^k*p^r := e ▸ dvd_mul_left y x
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp ((cy.pow_right k).dvd_of_dvd_mul_left dy)
    have hx := Nat.eq_of_mul_eq_mul_right (show 0 < p^i by positivity) ((prod i hi).trans e.symm)
    have h0 : i ≠ 0 := by
      rintro rfl
      simp at hx
      exact hne (by simp [hx])
    exact ⟨i,mem_Icc.mpr ⟨by omega,hi⟩,Prod.ext hx rfl⟩
  · intro i hi
    have hu : Odd (3^k*p^(r-i)) := (Odd.pow (by decide : Odd (3:ℕ))).mul po.pow
    have hv : Even (p^i-1) := by
      obtain ⟨a,ha⟩ := (po.pow : Odd (p^i))
      exact ⟨a,by omega⟩
    dsimp only
    rw [hv.neg_one_pow, hu.neg_one_pow, show 3*(3^k*p^(r-i)) = 3^(k+1)*p^(r-i) by ring]
    ring
