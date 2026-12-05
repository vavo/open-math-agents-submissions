import OMAStatements.S_mo_247496

-- WhatsUp's counterexample uses sequences supported at one index.
open OMA.S_mo_247496

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247496.main) := by
  let g (i j : ℕ) := decide (j = i)
  have inj : Function.Injective g := by
    intro i j h
    simpa [g] using congrFun h i
  intro h
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h ℚ (Set.range g) (Set.infinite_range_of_injective inj)
  have hm : MvPolynomial.X (Sum.inr i) ∈ I ℚ (g i) :=
    Ideal.subset_span ⟨i, by simp [g]⟩
  have hh := hi hm
  simp only [Set.mem_iUnion] at hh
  obtain ⟨_, ⟨j, rfl⟩, hj, hm⟩ := hh
  have hji : j ≠ i := fun e => hj (congrArg g e)
  let ev := MvPolynomial.eval (R := ℚ) (fun x : ℕ ⊕ ℕ => if x = Sum.inr i then 1 else 0)
  have le : I ℚ (g j) ≤ RingHom.ker ev := by
    rw [I, Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    by_cases e : m = j
    · subst m
      simp [RingHom.mem_ker, ev, g, hji]
    · simp [RingHom.mem_ker, ev, g, e]
  simpa [RingHom.mem_ker, ev] using le hm
