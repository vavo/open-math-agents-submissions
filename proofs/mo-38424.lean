import OMAStatements.S_mo_38424

open CategoryTheory Limits OMA.S_mo_38424

private theorem power_bijective (A : Type) :
    Function.Bijective (fun s : Set A =>
      {a | ∃ r : mems A, r.val.1 = s ∧ r.val.2 = a}) := by
  have h : (fun s : Set A => {a | ∃ r : mems A, r.val.1 = s ∧ r.val.2 = a}) = id := by
    funext s
    ext a
    change (∃ r : mems A, r.val.1 = s ∧ r.val.2 = a) ↔ a ∈ s
    constructor
    · rintro ⟨⟨⟨t, b⟩, ht⟩, hts, hba⟩
      change t = s at hts
      change b = a at hba
      subst t
      subst b
      exact ht
    · intro h
      exact ⟨⟨(s, a), h⟩, rfl, rfl⟩
  rw [h]
  exact Function.bijective_id

private theorem sum_bijective (A B : Type) :
    Function.Bijective (Sum.elim (@Sum.inl A B) (@Sum.inr A B)) := by
  have h : Sum.elim (@Sum.inl A B) (@Sum.inr A B) = id := by
    funext s
    cases s <;> rfl
  rw [h]
  exact Function.bijective_id

private theorem fst_preservesFiniteLimits :
    PreservesFiniteLimits (CategoryTheory.Prod.fst Type Type) := by
  let adj : CategoryTheory.Prod.sectL Type (PEmpty : Type) ⊣
      CategoryTheory.Prod.fst Type Type := Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => {
      toFun := fun f => f.1
      invFun := fun f => (f, TypeCat.ofHom (fun e : PEmpty => e.elim))
      left_inv := by
        intro f
        apply Prod.ext
        · rfl
        · ext e
          exact e.elim
      right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := by
      intros
      apply Prod.ext
      · rfl
      · ext e
        exact e.elim
    homEquiv_naturality_right := by intros; rfl }
  letI : PreservesLimits (CategoryTheory.Prod.fst Type Type) := adj.rightAdjoint_preservesLimits
  infer_instance

private theorem snd_preservesFiniteLimits :
    PreservesFiniteLimits (CategoryTheory.Prod.snd Type Type) := by
  let adj : CategoryTheory.Prod.sectR (PEmpty : Type) Type ⊣
      CategoryTheory.Prod.snd Type Type := Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => {
      toFun := fun f => f.2
      invFun := fun f => (TypeCat.ofHom (fun e : PEmpty => e.elim), f)
      left_inv := by
        intro f
        apply Prod.ext
        · ext e
          exact e.elim
        · rfl
      right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := by
      intros
      apply Prod.ext
      · ext e
        exact e.elim
      · rfl
    homEquiv_naturality_right := by intros; rfl }
  letI : PreservesLimits (CategoryTheory.Prod.snd Type Type) := adj.rightAdjoint_preservesLimits
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_38424.main := by
  let A : E := (Unit, PEmpty)
  let B : E := (PEmpty, Unit)
  let T : E := (Unit, Unit)
  let L : Models := ⟨CategoryTheory.Prod.fst _ _, fst_preservesFiniteLimits,
    fun X => power_bijective X.1, fun X Y => sum_bijective X.1 Y.1,
    ⟨()⟩, (inferInstance : Subsingleton Unit)⟩
  let R : Models := ⟨CategoryTheory.Prod.snd _ _, snd_preservesFiniteLimits,
    fun X => power_bijective X.2, fun X Y => sum_bijective X.2 Y.2,
    ⟨()⟩, (inferInstance : Subsingleton Unit)⟩
  let toSum : T ⟶ plus A B :=
    (TypeCat.ofHom (fun _ => Sum.inl ()), TypeCat.ofHom (fun _ => Sum.inr ()))
  let toTerminal : plus A B ⟶ T :=
    (TypeCat.ofHom (fun _ => ()), TypeCat.ofHom (fun _ => ()))
  have hret : toTerminal ≫ toSum = 𝟙 (plus A B) := by
    apply Prod.ext
    · ext a
      change Sum.inl () = a
      rcases a with u | e
      · cases u
        rfl
      · exact e.elim
    · ext b
      change Sum.inr () = b
      rcases b with e | u
      · exact e.elim
      · cases u
        rfl
  have inhabited (F : Models) : Nonempty (F.obj.obj A) ∨ Nonempty (F.obj.obj B) := by
    obtain ⟨t⟩ := F.property.2.2.2.1
    obtain ⟨g, _⟩ := (F.property.2.2.1 A B).2 (F.obj.map toSum t)
    rcases g with a | b
    · exact Or.inl ⟨a⟩
    · exact Or.inr ⟨b⟩
  have exclusive (F : Models) (a : F.obj.obj A) (b : F.obj.obj B) : False := by
    letI : Subsingleton (F.obj.obj T) := F.property.2.2.2.2
    have hinj : Function.Injective (F.obj.map toTerminal) := by
      intro x y hxy
      have hf (z : F.obj.obj (plus A B)) :
          F.obj.map toSum (F.obj.map toTerminal z) = z := by
        change ((F.obj.map toTerminal ≫ F.obj.map toSum) z) = z
        rw [← F.obj.map_comp, hret, F.obj.map_id]
        rfl
      simpa only [hf] using congrArg (F.obj.map toSum) hxy
    let g := Sum.elim (F.obj.map (inl A B)) (F.obj.map (inr A B))
    have heq : g (Sum.inl a) = g (Sum.inr b) :=
      hinj (Subsingleton.elim _ _)
    have bad : Sum.inl a = Sum.inr b := (F.property.2.2.1 A B).1 heq
    cases bad
  constructor
  · intro h
    letI : HasBinaryProducts Models := h
    let C := Limits.prod L R
    rcases inhabited C with ha | hb
    · obtain ⟨a⟩ := ha
      have e : PEmpty := (Limits.prod.snd : C ⟶ R).hom.app A a
      exact e.elim
    · obtain ⟨b⟩ := hb
      have e : PEmpty := (Limits.prod.fst : C ⟶ L).hom.app B b
      exact e.elim
  · intro h
    letI : HasBinaryCoproducts Models := h
    let C := Limits.coprod L R
    exact exclusive C ((Limits.coprod.inl : L ⟶ C).hom.app A ())
      ((Limits.coprod.inr : R ⟶ C).hom.app B ())
