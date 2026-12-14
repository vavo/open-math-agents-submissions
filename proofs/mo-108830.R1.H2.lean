import OMAReductions.R_mo_108830_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21aea6579a6fc545b533035390274590383e452c/proofs/mo-108830.lean (via LTS Wiki)

open scoped ContDiff Manifold
open Set

namespace OMA.SectorProof

private lemma sector_manifold
    {E A D F B M N : Type} {ι : Type} [Fintype ι] (i₀ : ι)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    [TopologicalSpace M] [ChartedSpace A M]
    [TopologicalSpace N] [ChartedSpace D N]
    (s : M → B) (hs : Continuous s) (f : M → N) (j : B → N)
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ j)
    (hsj : ∀ a b, f a = j b → s a = b)
    (hf : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, A) 𝓘(ℝ, D) ∞ f)
    (P : (ι → M) → Prop)
    (hP : ∀ g, P g ↔ ∀ i, f (g i) = j (s (g i₀))) :
    ∃ (_ : ChartedSpace (E × (ι → F)) {g // P g}),
      IsManifold 𝓘(ℝ, E × (ι → F)) ∞ {g // P g} := by
  classical
  let S := {g // P g}
  let H := E × (ι → F)
  let p (x : S) (i : ι) := hf (x.1 i)
  let b (x : S) := chartAt E (s (x.1 i₀))
  let d (x : S) (i : ι) := (p x i).domChart
  let c (x : S) (i : ι) := (p x i).codChart
  let q (x : S) (i : ι) := (p x i).equiv
  let e (x : S) (i : ι) := (d x i).trans (q x i).toHomeomorph.toOpenPartialHomeomorph
  have es (x : S) (i : ι) : (e x i).source = (d x i).source := by
    simp [e]
  have hcsource (x : S) (i : ι) {a : M} (ha : a ∈ (e x i).source) :
      f a ∈ (c x i).source :=
    (p x i).source_subset_preimage_source (es x i ▸ ha)
  have hecoord (x : S) (i : ι) {a : M} (ha : a ∈ (e x i).source) :
      (e x i a).1 = c x i (f a) := by
    have ha' : a ∈ (d x i).source := es x i ▸ ha
    have hx : d x i a ∈ ((d x i).extend 𝓘(ℝ, A)).target := by
      simpa using (d x i).map_source ha'
    have h := (p x i).writtenInCharts hx
    change c x i (f ((d x i).symm (d x i a))) = (q x i (d x i a)).1 at h
    rw [(d x i).left_inv ha'] at h
    exact h.symm
  let base (x : S) (z : H) := (b x).symm z.1
  let w (x : S) (i : ι) (z : H) := (c x i (j (base x z)), z.2 i)
  let a (x : S) (i : ι) (z : H) := (e x i).symm (w x i z)
  let src (x : S) : Set S := {y | s (y.1 i₀) ∈ (b x).source ∧ ∀ i, y.1 i ∈ (e x i).source}
  let U (x : S) : Set H := Prod.fst ⁻¹' (b x).target
  let V (x : S) : Set H := U x ∩ ⋂ i, (fun z => j (base x z)) ⁻¹' (c x i).source
  let tgt (x : S) : Set H := V x ∩ ⋂ i, w x i ⁻¹' (e x i).target
  have htgt (x : S) (z : H) :
      z ∈ tgt x ↔ z.1 ∈ (b x).target ∧
        (∀ i, j (base x z) ∈ (c x i).source) ∧ (∀ i, w x i z ∈ (e x i).target) := by
    simp [tgt, V, U, and_assoc]
  have hasrc (x : S) {z : H} (hz : z ∈ tgt x) (i : ι) : a x i z ∈ (e x i).source :=
    (e x i).map_target (((htgt x z).mp hz).2.2 i)
  have haf (x : S) {z : H} (hz : z ∈ tgt x) (i : ι) : f (a x i z) = j (base x z) := by
    have h := congrArg Prod.fst ((e x i).right_inv (((htgt x z).mp hz).2.2 i))
    change (e x i (a x i z)).1 = c x i (j (base x z)) at h
    rw [hecoord x i (hasrc x hz i)] at h
    exact (c x i).injOn (hcsource x i (hasrc x hz i)) (((htgt x z).mp hz).2.1 i) h
  have has (x : S) {z : H} (hz : z ∈ tgt x) : s (a x i₀ z) = base x z :=
    hsj _ _ (haf x hz i₀)
  let fw (x y : S) : H := (b x (s (y.1 i₀)), fun i => (e x i (y.1 i)).2)
  have hw (x y : S) (hy : y ∈ src x) (i : ι) : w x i (fw x y) = e x i (y.1 i) := by
    have hy' : s (y.1 i₀) ∈ (b x).source := hy.1
    change (c x i (j ((b x).symm (b x (s (y.1 i₀))))), (e x i (y.1 i)).2) = _
    rw [(b x).left_inv hy', ← (hP _).mp y.2 i, ← hecoord x i (hy.2 i)]
  have hwmem (x y : S) (hy : y ∈ src x) : fw x y ∈ tgt x := by
    refine (htgt _ _).mpr ⟨(b x).map_source hy.1, ?_, ?_⟩
    · intro i
      change j ((b x).symm (b x (s (y.1 i₀)))) ∈ (c x i).source
      rw [(b x).left_inv hy.1, ← (hP _).mp y.2 i]
      exact hcsource x i (hy.2 i)
    · intro i
      rw [hw x y hy i]
      exact (e x i).map_source (hy.2 i)
  have hbase (x : S) : ContinuousOn (base x) (U x) :=
    (b x).symm.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz)
  have hwcont (x : S) (i : ι) : ContinuousOn (w x i) (V x) := by
    exact ((c x i).continuousOn.comp
        ((hj.continuous.comp_continuousOn (hbase x)).mono inter_subset_left)
        (fun z hz => mem_iInter.mp hz.2 i)).prodMk
      (((continuous_apply i).comp continuous_snd).continuousOn)
  let back (x : S) (z : H) : S :=
    if hz : z ∈ tgt x then
      ⟨fun i => a x i z, (hP _).mpr (fun i => by rw [has x hz]; exact haf x hz i)⟩
    else x
  have hback (x : S) (z : H) (hz : z ∈ tgt x) (i : ι) : (back x z).1 i = a x i z := by
    simp [back, hz]
  let chart (x : S) : OpenPartialHomeomorph S H :=
    { toFun := fw x
      invFun := back x
      source := src x
      target := tgt x
      map_source' := hwmem x
      map_target' := by
        intro z hz
        change s ((back x z).1 i₀) ∈ (b x).source ∧ ∀ i, (back x z).1 i ∈ (e x i).source
        refine ⟨?_, fun i => ?_⟩
        · rw [hback x z hz, has x hz]
          exact (b x).map_target (((htgt x z).mp hz).1)
        · rw [hback x z hz]
          exact hasrc x hz i
      left_inv' := by
        intro y hy
        apply Subtype.ext
        funext i
        change (back x (fw x y)).1 i = y.1 i
        rw [hback x _ (hwmem x y hy)]
        change (e x i).symm (w x i (fw x y)) = y.1 i
        rw [hw x y hy i, (e x i).left_inv (hy.2 i)]
      right_inv' := by
        intro z hz
        apply Prod.ext
        · change b x (s ((back x z).1 i₀)) = z.1
          rw [hback x z hz, has x hz]
          exact (b x).right_inv (((htgt x z).mp hz).1)
        · funext i
          change (e x i ((back x z).1 i)).2 = z.2 i
          rw [hback x z hz]
          exact congrArg Prod.snd ((e x i).right_inv (((htgt x z).mp hz).2.2 i))
      open_source := by
        have heq : src x = (fun y : S => s (y.1 i₀)) ⁻¹' (b x).source ∩
            ⋂ i, (fun y : S => y.1 i) ⁻¹' (e x i).source := by
          ext y
          simp [src]
        rw [heq]
        exact ((b x).open_source.preimage (hs.comp ((continuous_apply i₀).comp continuous_subtype_val))).inter
          (isOpen_iInter_of_finite fun i => (e x i).open_source.preimage
            ((continuous_apply i).comp continuous_subtype_val))
      open_target := by
        have hU : IsOpen (U x) := (b x).open_target.preimage continuous_fst
        have hV : IsOpen (V x) := by
          simpa [V, preimage_iInter, Function.comp_def] using
            (hj.continuous.comp_continuousOn (hbase x)).isOpen_inter_preimage hU
              (isOpen_iInter_of_finite fun i => (c x i).open_source)
        have heq : tgt x = ⋂ i, V x ∩ w x i ⁻¹' (e x i).target := by
          ext z
          simp only [tgt, mem_inter_iff, mem_iInter]
          exact ⟨fun h i => ⟨h.1, h.2 i⟩, fun h => ⟨(h i₀).1, fun i => (h i).2⟩⟩
        rw [heq]
        exact isOpen_iInter_of_finite fun i =>
          (hwcont x i).isOpen_inter_preimage hV (e x i).open_target
      continuousOn_toFun := by
        apply ContinuousOn.prodMk
        · exact (b x).continuousOn.comp
            (hs.comp ((continuous_apply i₀).comp continuous_subtype_val)).continuousOn
            (fun _ hy => hy.1)
        · apply continuousOn_pi.mpr
          intro i
          exact continuous_snd.comp_continuousOn ((e x i).continuousOn.comp
            ((continuous_apply i).comp continuous_subtype_val).continuousOn (fun _ hy => hy.2 i))
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        apply continuousOn_pi.mpr
        intro i
        exact ((e x i).symm.continuousOn.comp ((hwcont x i).mono inter_subset_left)
          (fun z hz => ((htgt x z).mp hz).2.2 i)).congr (fun z hz => hback x z hz i) }
  let inst : ChartedSpace H S :=
    { atlas := Set.range chart
      chartAt := chart
      mem_chart_source := by
        intro x
        refine ⟨mem_chart_source _ _, fun i => ?_⟩
        change x.1 i ∈ (e x i).source
        rw [es]
        exact (p x i).mem_domChart_source
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  letI : ChartedSpace H S := inst
  refine ⟨inst, isManifold_of_contDiffOn _ _ _ ?_⟩
  intro e₁ e₂ h₁ h₂
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  let L := ((chart x).symm ≫ₕ chart y).source
  have hL (z : H) (hz : z ∈ L) : z ∈ tgt x ∧ back x z ∈ src y := hz
  have hb (g : S) : b g ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ B :=
    IsManifold.chart_mem_maximalAtlas _
  have hbmd : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ (base x) L :=
    (contMDiffOn_symm_of_mem_maximalAtlas (hb x)).comp contDiff_fst.contDiffOn.contMDiffOn
      (fun z hz => ((htgt x z).mp (hL z hz).1).1)
  have hfirst : ContDiffOn ℝ ∞ (fun z : H => b y (base x z)) L :=
    ((contMDiffOn_of_mem_maximalAtlas (hb y)).comp hbmd (fun z hz => by
      change base x z ∈ (b y).source
      rw [← has x (hL z hz).1, ← hback x z (hL z hz).1 i₀]
      exact (hL z hz).2.1)).contDiffOn
  have hsecond (i : ι) : ContDiffOn ℝ ∞ (fun z : H => (e y i (a x i z)).2) L := by
    have h1 : ContDiffOn ℝ ∞ (fun z : H => c x i (j (base x z))) L :=
      ((contMDiffOn_of_mem_maximalAtlas (p x i).codChart_mem_maximalAtlas).comp
        ((hj.contMDiffOn (s := Set.univ)).comp hbmd (fun _ _ => mem_univ _))
        (fun z hz => ((htgt x z).mp (hL z hz).1).2.1 i)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (w x i) L :=
      h1.prodMk (((contDiff_apply ℝ F i).comp contDiff_snd).contDiffOn)
    have h3 : ContDiffOn ℝ ∞ (fun z : H => (q x i).symm (w x i z)) L :=
      (q x i).symm.contDiff.comp_contDiffOn h2
    have h4 : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, A) ∞ (a x i) L :=
      (contMDiffOn_symm_of_mem_maximalAtlas (p x i).domChart_mem_maximalAtlas).comp
        h3.contMDiffOn (fun z hz => by
          have hmem := ((htgt x z).mp (hL z hz).1).2.2 i
          simpa [e, OpenPartialHomeomorph.trans_target] using hmem)
    have h5 : ContDiffOn ℝ ∞ (fun z : H => d y i (a x i z)) L :=
      ((contMDiffOn_of_mem_maximalAtlas (p y i).domChart_mem_maximalAtlas).comp h4
        (fun z hz => by
          change a x i z ∈ (d y i).source
          rw [← es, ← hback x z (hL z hz).1 i]
          exact (hL z hz).2.2 i)).contDiffOn
    exact contDiff_snd.comp_contDiffOn ((q y i).contDiff.comp_contDiffOn h5)
  have hchange : ContDiffOn ℝ ∞ (fun z : H => chart y ((chart x).symm z)) L := by
    refine (hfirst.prodMk (contDiffOn_pi.mpr hsecond)).congr ?_
    intro z hz
    symm
    change (b y (base x z), fun i => (e y i (a x i z)).2) = fw y (back x z)
    apply Prod.ext
    · change b y (base x z) = b y (s ((back x z).1 i₀))
      rw [hback x z (hL z hz).1, has x (hL z hz).1]
    · funext i
      change (e y i (a x i z)).2 = (e y i ((back x z).1 i)).2
      rw [hback x z (hL z hz).1]
  simpa [L, Function.comp_def] using hchange

end OMA.SectorProof

theorem OMA.solution : OMA.R_mo_108830_R1.H2 := by
  intro E D F B A _ _ _ _ _ _ _ _ _ _ _ _ s h _ k
  refine OMA.SectorProof.sector_manifold (0 : Fin (k + 1)) s h.contMDiff.continuous
    s id contMDiff_id (fun _ _ h => h) h _ ?_
  simp
