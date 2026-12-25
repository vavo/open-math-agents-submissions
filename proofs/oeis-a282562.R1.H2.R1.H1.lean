import OMAReductions.R_oeis_a282562_R1_H2_R1

-- Credit: @vavo

private lemma normEq (x y a b : ℕ) (ha : 2*x = a^2+y) (hb : b = x+2*y) :
    5*(x^2+y^2) = a^4+b^2 := by
  subst b
  have h : 2*(x:ℤ) = (a:ℤ)^2+y := by exact_mod_cast ha
  suffices 5*((x:ℤ)^2+(y:ℤ)^2) = (a:ℤ)^4+(x+2*(y:ℤ))^2 by exact_mod_cast this
  linear_combination (2*x-y+(a:ℤ)^2)*h

theorem OMA.solution : OMA.R_oeis_a282562_R1_H2_R1.H1 := by
  intro m
  constructor
  · rintro ⟨x,y,rfl,k,hk⟩
    have ha : 2*x = k.natAbs^2+y := by
      have he : (k:ℤ)*k = (k.natAbs:ℤ)^2 := by
        rw [Int.natCast_natAbs]
        rcases le_total 0 k with h | h
        · rw [abs_of_nonneg h, sq]
        · rw [abs_of_nonpos h]; ring
      have hi : 2*(x:ℤ) = (k.natAbs:ℤ)^2 + y := by omega
      exact_mod_cast hi
    exact ⟨k.natAbs,x+2*y,normEq _ _ _ _ ha rfl,by omega,by omega⟩
  · rintro ⟨a,b,rfl,ha,x,hx⟩
    let y := 2*x-a^2
    have he : 2*x = a^2+y := by unfold y; omega
    refine ⟨x,y,(normEq _ _ _ _ he (by omega : b=x+2*y)).symm,(a:ℤ),?_⟩
    have hi : 2*(x:ℤ) = (a:ℤ)^2+y := by exact_mod_cast he
    rw [hi, add_sub_cancel_right, sq]
