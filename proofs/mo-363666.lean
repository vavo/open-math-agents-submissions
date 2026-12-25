import OMAStatements.S_mo_363666

-- Credit: @vavo

theorem OMA.solution : type_of% @OMA.S_mo_363666.main := by
  intro V _ _ T F m d c hm _ hT hF hc P
  have fixed (w : V) : T (P w) = P w := by
    let f := fun i : ℕ => (T ^ i) w
    have shift : T (P w) = ∑ i ∈ Finset.range m, f (i + 1) := by
      simp only [P, f, map_sum, pow_succ', Module.End.mul_apply]
    have h := (Finset.sum_range_succ' f m).symm.trans (Finset.sum_range_succ f m)
    have h0 : f 0 = w := by simp [f]
    have hlast : f m = w := hT w
    rw [h0, hlast] at h
    exact shift.trans (add_right_cancel h)
  have image (v : V) : T v = v ↔ ∃ w, P w = v := by
    refine ⟨fun hv => ⟨(m : ℂ)⁻¹ • v, ?_⟩, ?_⟩
    · have hpow (i : ℕ) : (T ^ i) v = v := by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, hv]
      have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp only [P, map_smul, hpow, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hm']
    · rintro ⟨w, rfl⟩
      exact fixed w
  refine ⟨image, fun v => (image _).mp (hF _ (fixed v)), ?_⟩
  intro v z hv hz
  have hp (i : ℕ) : (F ^ i) (P v) = z ^ i • P v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hz, smul_smul, pow_succ]
  have he : z ^ d = c := smul_left_injective ℂ hv ((hp d).symm.trans (hc _))
  rw [← norm_pow, he]
