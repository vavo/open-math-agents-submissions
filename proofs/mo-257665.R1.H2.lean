import OMAReductions.R_mo_257665_R1

-- Credit: @vavo

open OMA.S_mo_257665 Set Topology Submodule
open scoped unitInterval RealInnerProductSpace

private theorem line :
    ∃ f : ℝ → I, IsOpenEmbedding f ∧ ∀ y, y ∈ range f ↔ ¬ (y = 0 ∨ y = 1) := by
  let e := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let a := (Homeomorph.addRight (1:ℝ)).trans (Homeomorph.mulRight₀ (2:ℝ)⁻¹ (by norm_num))
  let g : ℝ → ℝ := a ∘ Subtype.val ∘ e
  have emb : IsEmbedding g := a.isEmbedding.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  have form (x : ℝ) : g x = ((e x).val + 1) * 2⁻¹ := rfl
  have good (x : ℝ) : 0 < g x ∧ g x < 1 := by
    rw [form]
    obtain ⟨l,r⟩ := (e x).property
    constructor <;> linarith
  let f : ℝ → I := fun x => ⟨g x, (good x).1.le, (good x).2.le⟩
  have ran : range f = (Subtype.val : I → ℝ) ⁻¹' Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact good x
    · intro hy
      change 0 < y.val ∧ y.val < 1 at hy
      let z : Ioo (-1:ℝ) 1 := ⟨2*y.val-1, by constructor <;> linarith [hy.1,hy.2]⟩
      refine ⟨e.symm z, Subtype.ext ?_⟩
      change g (e.symm z) = y.val
      rw [form, e.apply_symm_apply]
      dsimp [z]
      ring
  refine ⟨f, ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp emb, ?_⟩, ?_⟩
  · rw [ran]
    exact isOpen_Ioo.preimage continuous_subtype_val
  · intro y
    rw [ran]
    change 0 < y.val ∧ y.val < 1 ↔ _
    rw [not_or]
    exact and_congr (show 0 < y ↔ y ≠ 0 from lt_iff_le_and_ne.trans
      (by simp [show (0:I) ≤ y from y.property.1, ne_comm])) (show y < 1 ↔ y ≠ 1 by
        rw [lt_iff_le_and_ne]; simp [show y ≤ (1:I) from y.property.2])

private abbrev Box3 := Fin 3 → I

private theorem collapse (x : Sphere 3) :
    ∃ q : C(Box3, Sphere 3), Function.Surjective q ∧
      (∀ z ∈ Cube.boundary (Fin 3), q z = x) ∧
      ∀ z w, q z = q w → z = w ∨ z ∈ Cube.boundary (Fin 3) ∧ w ∈ Cube.boundary (Fin 3) := by
  classical
  obtain ⟨f,hf,rf⟩ := line
  let V := Fin 3 → ℝ
  let i : V → Box3 := Pi.map (fun _ => f)
  have hi : IsOpenEmbedding i := IsOpenEmbedding.piMap (fun _ => hf)
  have inside (z : Box3) : z ∈ range i ↔ z ∉ Cube.boundary (Fin 3) := by
    unfold i
    rw [range_piMap]
    simp [Set.mem_pi, rf, Cube.boundary]
  have hv : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have nz : x.val ≠ 0 := fun he => by rw [he, norm_zero] at hv; exact zero_ne_one hv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3+1))) = Module.finrank ℝ V + 1) :=
    ⟨by simp [V]⟩
  have dim : Module.finrank ℝ V = Module.finrank ℝ (ℝ ∙ x.val)ᗮ :=
    (Submodule.finrank_orthogonal_span_singleton nz).symm
  let e : V ≃ₜ (ℝ ∙ x.val)ᗮ := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim).some
  let j : V → Sphere 3 := (stereographic hv).symm ∘ e
  have hj : IsOpenEmbedding j := (isOpenEmbedding_stereographic_symm hv).comp e.isOpenEmbedding
  have rj : range j = {x}ᶜ := by
    unfold j
    rw [e.surjective.range_comp, range_stereographic_symm hv x.property]
  let q := fun z => if z ∈ range i then j (Function.invFun i z) else x
  have qi (v : V) : q (i v) = j v := by
    simp only [q, if_pos (mem_range_self v), Function.leftInverse_invFun hi.injective v]
  have out (z : Box3) (hz : z ∉ range i) : q z = x := if_neg hz
  have pre (s : Set (Sphere 3)) (hs : x ∉ s) : q ⁻¹' s = i '' (j ⁻¹' s) := by
    ext z
    constructor
    · intro h
      by_cases hz : z ∈ range i
      · obtain ⟨v,rfl⟩ := hz
        exact ⟨v, by simpa only [mem_preimage, qi] using h, rfl⟩
      · exact (hs (out z hz ▸ (show q z ∈ s from h))).elim
    · rintro ⟨v,hv',rfl⟩
      simpa only [mem_preimage, qi] using hv'
  have cq : Continuous q := by
    rw [continuous_def]
    intro s hs
    by_cases h : x ∈ s
    · rw [← isClosed_compl_iff, ← preimage_compl, pre _ (not_not.mpr h)]
      apply IsCompact.isClosed
      apply IsCompact.image _ hi.continuous
      rw [hj.toIsEmbedding.isCompact_iff, image_preimage_eq_of_subset]
      · exact hs.isClosed_compl.isCompact
      · rw [rj]
        exact compl_subset_compl.mpr (singleton_subset_iff.mpr h)
    · rw [pre s h]
      exact hi.isOpenMap _ (hs.preimage hj.continuous)
  refine ⟨⟨q,cq⟩, ?_, fun z hz => out z (fun h => (inside z).mp h hz), ?_⟩
  · intro y
    by_cases h : y = x
    · exact ⟨0, (out 0 (fun t => (inside 0).mp t ⟨0, Or.inl rfl⟩)).trans h.symm⟩
    obtain ⟨v,rfl⟩ : y ∈ range j := by rw [rj]; exact h
    exact ⟨i v, qi v⟩
  · intro z w eq
    change q z = q w at eq
    have away (v : V) : q (i v) ≠ x := by
      rw [qi]
      have h : j v ∈ range j := mem_range_self v
      rw [rj] at h
      exact h
    by_cases a : z ∈ range i <;> by_cases b : w ∈ range i
    · obtain ⟨v,rfl⟩ := a
      obtain ⟨u,rfl⟩ := b
      rw [qi,qi] at eq
      exact .inl (congrArg i (hj.injective eq))
    · obtain ⟨v,rfl⟩ := a
      exact (away v (eq.trans (out w b))).elim
    · obtain ⟨u,rfl⟩ := b
      exact (away u (eq.symm.trans (out z a))).elim
    · exact .inr ⟨Classical.byContradiction fun h => a ((inside z).mpr h), Classical.byContradiction fun h => b ((inside w).mpr h)⟩

theorem OMA.solution : OMA.R_mo_257665_R1.H2 := by
  intro Y top x g sub p
  obtain ⟨q, sur, bd, fibers⟩ := collapse x
  let l : GenLoop (Fin 3) Y (g x) := ⟨g.comp q, fun z hz => congrArg g (bd z hz)⟩
  have eq : (Quotient.mk (GenLoop.Homotopic.setoid (Fin 3) (g x)) l :
      HomotopyGroup.Pi 3 Y (g x)) = Quotient.mk _ GenLoop.const :=
    @Subsingleton.elim _ sub _ _
  have null : GenLoop.Homotopic l GenLoop.const := Quotient.exact eq
  obtain ⟨H⟩ := null
  let Q : C(I × Box3, I × Sphere 3) := (ContinuousMap.id I).prodMap q
  have quo : IsQuotientMap Q := by
    apply Q.continuous.isClosedMap.isQuotientMap Q.continuous
    rintro ⟨t,y⟩
    obtain ⟨z,rfl⟩ := sur y
    exact ⟨(t,z), rfl⟩
  have fixed (t : I) (z : Box3) (hz : z ∈ Cube.boundary (Fin 3)) :
      H (t,z) = g x := (H.eq_fst t hz).trans (l.property z hz)
  have fac : Function.FactorsThrough H.toHomotopy.toContinuousMap Q := by
    rintro ⟨t,z⟩ ⟨s,w⟩ h
    change (t,q z) = (s,q w) at h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    rcases fibers z w e with rfl | ⟨hz,hw⟩
    · rfl
    · exact (fixed _ z hz).trans (fixed _ w hw).symm
  let L := quo.lift H.toHomotopy.toContinuousMap fac
  have liftEq (t : I) (z : Box3) : L (t,q z) = H (t,z) :=
    DFunLike.congr_fun (quo.lift_comp H.toHomotopy.toContinuousMap fac) (t,z)
  refine ⟨{ toFun := fun w => L (w.1,p.val w.2)
            continuous_toFun := L.continuous.comp
              (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    change L (0,p.val z) = g (p.val z)
    obtain ⟨w,hw⟩ := sur (p.val z)
    rw [← hw, liftEq]
    exact H.toHomotopy.map_zero_left w
  · intro z
    change L (1,p.val z) = g x
    obtain ⟨w,hw⟩ := sur (p.val z)
    rw [← hw, liftEq]
    exact H.toHomotopy.map_one_left w
  · intro t z hz
    change L (t,p.val z) = g (p.val z)
    rw [p.property z hz]
    have zero : (0 : Box3) ∈ Cube.boundary (Fin 3) := ⟨0,Or.inl rfl⟩
    exact (congrArg (fun v => L (t,v)) (bd 0 zero).symm).trans
      ((liftEq t 0).trans (fixed t 0 zero))
