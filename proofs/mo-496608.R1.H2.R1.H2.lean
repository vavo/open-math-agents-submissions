import OMAReductions.R_mo_496608_R1_H2_R1

-- Credit: @vavo

private noncomputable def specializeField (L : Type) [Field L] [Algebra ℚ L]
    [Algebra.FiniteType ℚ L] : L →ₐ[ℚ] AlgebraicClosure ℚ := by
  have : Module.Finite ℚ L := finite_of_finite_type_of_isJacobsonRing ℚ L
  exact IsAlgClosed.lift

theorem OMA.solution : OMA.R_mo_496608_R1_H2_R1.H2 := by
  classical
  intro n m K inst ch x h
  let s := Set.range (fun p : Fin m × Fin n => x p.1 p.2)
  let A := Algebra.adjoin ℚ s
  have : Algebra.FiniteType ℚ A :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨I, maxI⟩ := Ideal.exists_maximal A
  let : Algebra ℚ (A ⧸ I) := inferInstance
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  have : Algebra.FiniteType ℚ (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ I) (Ideal.Quotient.mkₐ_surjective ℚ I)
  let e : (A ⧸ I) →ₐ[ℚ] AlgebraicClosure ℚ := specializeField (A ⧸ I)
  let g := e.comp (Ideal.Quotient.mkₐ ℚ I)
  let y : Fin m → Fin n → A := fun i a => ⟨x i a, Algebra.subset_adjoin (s:=s) ⟨(i,a),rfl⟩⟩
  refine ⟨fun i a => g (y i a), ?_⟩
  intro i j ne
  have eq : (∏ a, (y i a - y j a))^2 = 1 := by
    have inj : Function.Injective A.val := fun _ _ e => Subtype.ext e
    apply inj
    rw [map_pow, map_prod, map_one]
    exact h i j ne
  simpa only [map_pow, map_prod, map_sub, map_one] using congrArg g eq
