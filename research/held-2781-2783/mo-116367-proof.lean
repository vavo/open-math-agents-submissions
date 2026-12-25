import OMAStatements.S_mo_116367

-- Credit: @vavo
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_116367.main := by
  intro C inst
  have dichotomy (X : C) (S : Sieve X) : S = ⊤ ∨ S = ⊥ := by
    by_cases h : S = ⊤
    · exact Or.inl h
    right
    apply bot_unique
    intro Y f hf
    apply False.elim
    apply h
    apply Sieve.id_mem_iff_eq_top.mp
    simpa using S.downward_closed hf (inv f)
  have cover (J : GrothendieckTopology C) (X : C) (S : Sieve X) :
      S ∈ J X ↔ S = ⊤ ∨ (S = ⊥ ∧ ⊥ ∈ J X) := by
    constructor
    · intro h
      rcases dichotomy X S with e|e
      · exact Or.inl e
      · exact Or.inr ⟨e,e ▸ h⟩
    · rintro (rfl|⟨rfl,h⟩)
      · exact J.top_mem X
      · exact h
  have sheaf (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type 1) :
      Presieve.IsSheaf J P ↔ ∀ X : C, ⊥ ∈ J X → ∃! _s : P.obj (Opposite.op X), True := by
    constructor
    · intro h X hx
      let x : Presieve.FamilyOfElements P (⊥ : Sieve X).arrows := fun _ _ he => False.elim he
      have compat : x.Compatible := by
        intro _ _ _ _ _ _ _ h₁
        exact False.elim h₁
      obtain ⟨t,_,ht⟩ := h ⊥ hx x compat
      exact ⟨t,trivial,fun y _ => ht y (fun _ _ he => False.elim he)⟩
    · intro h X S hs
      rcases (cover J X S).mp hs with rfl|⟨rfl,hb⟩
      · exact Presieve.isSheafFor_top P
      · intro x _
        obtain ⟨t,_,ht⟩ := h X hb
        exact ⟨t,fun _ _ he => False.elim he,fun y _ => ht y trivial⟩
  refine ⟨cover,⟨?_,?_⟩,sheaf,?_⟩
  · rintro J X Y ⟨f⟩ hx
    simpa using J.pullback_stable (inv f) hx
  · intro Z hz
    let J : GrothendieckTopology C := {
      sieves := fun X => {S | S = ⊤ ∨ X ∈ Z}
      top_mem' := fun _ => Or.inl rfl
      pullback_stable' := by
        intro X Y S f hs
        rcases hs with rfl|h
        · exact Or.inl Sieve.pullback_top
        · exact Or.inr (hz X Y ⟨inv f⟩ h)
      transitive' := by
        intro X S hs R hr
        rcases hs with rfl|h
        · simpa using hr (f := 𝟙 X) trivial
        · exact Or.inr h }
    have mem (X : C) : ⊥ ∈ J X ↔ X ∈ Z := by
      change (⊥ : Sieve X) = ⊤ ∨ X ∈ Z ↔ _
      have ne : (⊥ : Sieve X) ≠ ⊤ := fun e => Sieve.id_mem_iff_eq_top.mpr e
      simp [ne]
    refine ⟨J,mem,?_⟩
    intro K hk
    apply GrothendieckTopology.ext
    funext X
    apply Set.ext
    intro S
    rw [cover K X S,cover J X S,hk,mem]
  · intro J h
    constructor
    · intro X S hs
      exact ((cover J X S).mp hs).resolve_right fun e => h X e.2
    · exact fun P => (sheaf J P).mpr fun X hx => False.elim (h X hx)
