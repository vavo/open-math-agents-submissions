import OMAReductions.R_oeis_a273432_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a273432_R1_H2_R1.H2 := by
  intro d a b hd ha u v w
  by_cases huv : u ≤ v
  · exact ⟨d*u, d*v, d*w, Nat.mul_le_mul_left d huv, by ring⟩
  have h₁ : a*u ≤ 3*b*u := Nat.mul_le_mul_right u ha
  have h₂ : 2*b*v ≤ 3*b*u :=
    Nat.mul_le_mul (by omega) (by omega)
  have hid : d^2 * (w^2 + 2*v^2 + 3*u^2) + 3*(2*(a*u)*(2*b*v)) =
      (d*w)^2 + 2*(a*v + 3*b*u)^2 + 3*((a*u)^2 + (2*b*v)^2) := by
    rw [mul_pow d w, hd]
    ring
  have diff (x y : ℕ) (hy : y ≤ x) :
      (x-y)^2 + 2*x*y = x^2 + y^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hy
    rw [Nat.add_sub_cancel_left]
    ring
  by_cases h : 2*b*v ≤ a*u
  · refine ⟨a*u - 2*b*v, a*v + 3*b*u, d*w, by omega, ?_⟩
    linarith only [hid, diff _ _ h]
  · refine ⟨2*b*v - a*u, a*v + 3*b*u, d*w, by omega, ?_⟩
    linarith only [hid, diff _ _ (le_of_not_ge h)]
