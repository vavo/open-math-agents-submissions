import OMAReductions.R_oeis_a131280_R2_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a131280_R2_H1_R1.H1 := by
  intro k z hz ne
  let N := 2^k
  have pos : 0 < N := by unfold N; positivity
  let P := fun i : ℕ => i*(2*i^2+1)/3
  have triple (i : ℕ) : 3*P i = i*(2*i^2+1) := by
    apply Nat.mul_div_cancel'
    rw [← Nat.modEq_zero_iff_dvd]
    have h := Nat.mod_modEq i 3
    refine (h.mul ((((h.pow 2).mul_left 2).add_right 1))).symm.trans ?_
    have lt := Nat.mod_lt i (by decide : 0 < 3)
    rcases show i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 by omega with e|e|e <;> rw [e] <;> decide
  let f := fun i : Fin N => (⟨P i % N,Nat.mod_lt _ pos⟩ : Fin N)
  have inj : Function.Injective f := by
    intro i j h
    have e : P i ≡ P j [MOD N] := congrArg Fin.val h
    have eq := (e.mul_left 3).add_right (2*i.val*j.val*(i.val+j.val))
    rw [triple,triple] at eq
    let c := 2*(i.val^2+i.val*j.val+j.val^2)+1
    have cop : Nat.Coprime N c := (Nat.coprime_two_left.mpr (show Odd c from ⟨_, rfl⟩)).pow_left k
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ i.isLt j.isLt
    apply Nat.ModEq.cancel_right_of_coprime cop
    convert eq using 1 <;> unfold c <;> ring
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  have red (i : ℕ) : z^(i%N) = z^i := by
    conv => rhs; rw [← Nat.mod_add_div i N, pow_add, pow_mul, show z^N = 1 from hz, one_pow, mul_one]
  calc
    _ = ∑ i : Fin N, z^(E i).val := by
      apply Finset.sum_congr rfl
      intro i _
      exact (red (P i)).symm
    _ = ∑ i : Fin N, z^i.val := E.sum_comp (fun i : Fin N => z^i.val)
    _ = ∑ i ∈ Finset.range N, z^i := Fin.sum_univ_eq_sum_range (fun i => z^i) N
    _ = 0 := (mul_eq_zero.mp ((geom_sum_mul z N).trans (sub_eq_zero.mpr hz))).resolve_right
      (sub_ne_zero.mpr ne)
