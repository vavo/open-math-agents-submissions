import OMAReductions.R_mo_108830_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21aea6579a6fc545b533035390274590383e452c/proofs/mo-108830.lean (via LTS Wiki)

open scoped ContDiff Manifold
open Set

namespace OMA.SectorProof

private lemma sector_manifold
    {E A D F B M N : Type}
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
    (P : M → Prop)
    (hP : ∀ g, P g ↔ f g = j (s g)) :
    ∃ (_ : ChartedSpace (E × F) {g // P g}),
      IsManifold 𝓘(ℝ, E × F) ∞ {g // P g} ∧
      Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E × F) 𝓘(ℝ, E) ∞
        (fun a : {g // P g} => s a.1) := by
  classical
  let S := {g // P g}
  let H := E × F
  let p (x : S) := hf (x.1)
  let b (x : S) := chartAt E (s (x.1))
  let d (x : S) := (p x).domChart
  let c (x : S) := (p x).codChart
  let q (x : S) := (p x).equiv
  let e (x : S) := (d x).trans (q x).toHomeomorph.toOpenPartialHomeomorph
  have es (x : S) : (e x).source = (d x).source := by
    simp [e]
  have hcsource (x : S) {a : M} (ha : a ∈ (e x).source) :
      f a ∈ (c x).source :=
    (p x).source_subset_preimage_source (es x ▸ ha)
  have hecoord (x : S) {a : M} (ha : a ∈ (e x).source) :
      (e x a).1 = c x (f a) := by
    have ha' : a ∈ (d x).source := es x ▸ ha
    have hx : d x a ∈ ((d x).extend 𝓘(ℝ, A)).target := by
      simpa using (d x).map_source ha'
    have h := (p x).writtenInCharts hx
    change c x (f ((d x).symm (d x a))) = (q x (d x a)).1 at h
    rw [(d x).left_inv ha'] at h
    exact h.symm
  let base (x : S) (z : H) := (b x).symm z.1
  let w (x : S) (z : H) := (c x (j (base x z)), z.2)
  let a (x : S) (z : H) := (e x).symm (w x z)
  let src (x : S) : Set S := {y | s (y.1) ∈ (b x).source ∧ y.1 ∈ (e x).source}
  let U (x : S) : Set H := Prod.fst ⁻¹' (b x).target
  let V (x : S) : Set H := U x ∩ (fun z => j (base x z)) ⁻¹' (c x).source
  let tgt (x : S) : Set H := V x ∩ w x ⁻¹' (e x).target
  have htgt (x : S) (z : H) :
      z ∈ tgt x ↔ z.1 ∈ (b x).target ∧
        (j (base x z) ∈ (c x).source) ∧ (w x z ∈ (e x).target) := by
    simp [tgt, V, U, and_assoc]
  have hasrc (x : S) {z : H} (hz : z ∈ tgt x) : a x z ∈ (e x).source :=
    (e x).map_target (((htgt x z).mp hz).2.2)
  have haf (x : S) {z : H} (hz : z ∈ tgt x) : f (a x z) = j (base x z) := by
    have h := congrArg Prod.fst ((e x).right_inv (((htgt x z).mp hz).2.2))
    change (e x (a x z)).1 = c x (j (base x z)) at h
    rw [hecoord x (hasrc x hz)] at h
    exact (c x).injOn (hcsource x (hasrc x hz)) (((htgt x z).mp hz).2.1) h
  have has (x : S) {z : H} (hz : z ∈ tgt x) : s (a x z) = base x z :=
    hsj _ _ (haf x hz)
  let fw (x y : S) : H := (b x (s (y.1)), (e x (y.1)).2)
  have hw (x y : S) (hy : y ∈ src x) : w x (fw x y) = e x (y.1) := by
    have hy' : s (y.1) ∈ (b x).source := hy.1
    change (c x (j ((b x).symm (b x (s (y.1))))), (e x (y.1)).2) = _
    rw [(b x).left_inv hy', ← (hP _).mp y.2, ← hecoord x (hy.2)]
  have hwmem (x y : S) (hy : y ∈ src x) : fw x y ∈ tgt x := by
    refine (htgt _ _).mpr ⟨(b x).map_source hy.1, ?_, ?_⟩
    · change j ((b x).symm (b x (s (y.1)))) ∈ (c x).source
      rw [(b x).left_inv hy.1, ← (hP _).mp y.2]
      exact hcsource x (hy.2)
    · rw [hw x y hy]
      exact (e x).map_source (hy.2)
  have hbase (x : S) : ContinuousOn (base x) (U x) :=
    (b x).symm.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz)
  have hwcont (x : S) : ContinuousOn (w x) (V x) := by
    exact ((c x).continuousOn.comp
        ((hj.continuous.comp_continuousOn (hbase x)).mono inter_subset_left)
        (fun z hz => hz.2)).prodMk
      (continuous_snd.continuousOn)
  let back (x : S) (z : H) : S :=
    if hz : z ∈ tgt x then
      ⟨a x z, (hP _).mpr (by rw [has x hz]; exact haf x hz)⟩
    else x
  have hback (x : S) (z : H) (hz : z ∈ tgt x) : (back x z).1 = a x z := by
    simp [back, hz]
  let chart (x : S) : OpenPartialHomeomorph S H :=
    { toFun := fw x
      invFun := back x
      source := src x
      target := tgt x
      map_source' := hwmem x
      map_target' := by
        intro z hz
        change s ((back x z).1) ∈ (b x).source ∧ (back x z).1 ∈ (e x).source
        refine ⟨?_, ?_⟩
        · rw [hback x z hz, has x hz]
          exact (b x).map_target (((htgt x z).mp hz).1)
        · rw [hback x z hz]
          exact hasrc x hz
      left_inv' := by
        intro y hy
        apply Subtype.ext
        change (back x (fw x y)).1 = y.1
        rw [hback x _ (hwmem x y hy)]
        change (e x).symm (w x (fw x y)) = y.1
        rw [hw x y hy, (e x).left_inv (hy.2)]
      right_inv' := by
        intro z hz
        apply Prod.ext
        · change b x (s ((back x z).1)) = z.1
          rw [hback x z hz, has x hz]
          exact (b x).right_inv (((htgt x z).mp hz).1)
        · change (e x ((back x z).1)).2 = z.2
          rw [hback x z hz]
          exact congrArg Prod.snd ((e x).right_inv (((htgt x z).mp hz).2.2))
      open_source := by
        exact ((b x).open_source.preimage (hs.comp continuous_subtype_val)).inter
          ((e x).open_source.preimage continuous_subtype_val)
      open_target := by
        have hU : IsOpen (U x) := (b x).open_target.preimage continuous_fst
        have hV : IsOpen (V x) :=
          (hj.continuous.comp_continuousOn (hbase x)).isOpen_inter_preimage hU (c x).open_source
        exact (hwcont x).isOpen_inter_preimage hV (e x).open_target
      continuousOn_toFun := by
        apply ContinuousOn.prodMk
        · exact (b x).continuousOn.comp (hs.comp continuous_subtype_val).continuousOn
            (fun _ hy => hy.1)
        · exact continuous_snd.comp_continuousOn ((e x).continuousOn.comp
            continuous_subtype_val.continuousOn (fun _ hy => hy.2))
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        exact ((e x).symm.continuousOn.comp ((hwcont x).mono inter_subset_left)
          (fun z hz => ((htgt x z).mp hz).2.2)).congr (fun z hz => hback x z hz) }
  let inst : ChartedSpace H S :=
    { atlas := Set.range chart
      chartAt := chart
      mem_chart_source := by
        intro x
        refine ⟨mem_chart_source _ _, ?_⟩
        change x.1 ∈ (e x).source
        rw [es]
        exact (p x).mem_domChart_source
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  letI : ChartedSpace H S := inst
  haveI hi : IsManifold 𝓘(ℝ, H) ∞ S := by
    apply isManifold_of_contDiffOn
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
        rw [← has x (hL z hz).1, ← hback x z (hL z hz).1]
        exact (hL z hz).2.1)).contDiffOn
    have hsecond : ContDiffOn ℝ ∞ (fun z : H => (e y (a x z)).2) L := by
      have h1 : ContDiffOn ℝ ∞ (fun z : H => c x (j (base x z))) L :=
        ((contMDiffOn_of_mem_maximalAtlas (p x).codChart_mem_maximalAtlas).comp
          ((hj.contMDiffOn (s := Set.univ)).comp hbmd (fun _ _ => mem_univ _))
          (fun z hz => ((htgt x z).mp (hL z hz).1).2.1)).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (w x) L :=
        h1.prodMk (contDiff_snd.contDiffOn)
      have h3 : ContDiffOn ℝ ∞ (fun z : H => (q x).symm (w x z)) L :=
        (q x).symm.contDiff.comp_contDiffOn h2
      have h4 : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, A) ∞ (a x) L :=
        (contMDiffOn_symm_of_mem_maximalAtlas (p x).domChart_mem_maximalAtlas).comp
          h3.contMDiffOn (fun z hz => by
            have hmem := ((htgt x z).mp (hL z hz).1).2.2
            simpa [e, OpenPartialHomeomorph.trans_target] using hmem)
      have h5 : ContDiffOn ℝ ∞ (fun z : H => d y (a x z)) L :=
        ((contMDiffOn_of_mem_maximalAtlas (p y).domChart_mem_maximalAtlas).comp h4
          (fun z hz => by
            change a x z ∈ (d y).source
            rw [← es, ← hback x z (hL z hz).1]
            exact (hL z hz).2.2)).contDiffOn
      exact contDiff_snd.comp_contDiffOn ((q y).contDiff.comp_contDiffOn h5)
    have hchange : ContDiffOn ℝ ∞ (fun z : H => chart y ((chart x).symm z)) L := by
      refine (hfirst.prodMk hsecond).congr ?_
      intro z hz
      symm
      change (b y (base x z), (e y (a x z)).2) = fw y (back x z)
      apply Prod.ext
      · change b y (base x z) = b y (s ((back x z).1))
        rw [hback x z (hL z hz).1, has x (hL z hz).1]
      · change (e y (a x z)).2 = (e y ((back x z).1)).2
        rw [hback x z (hL z hz).1]
    simpa [L, Function.comp_def] using hchange
  refine ⟨inst, hi, ?_⟩
  · intro x
    apply Manifold.IsSubmersionAtOfComplement.mk_of_charts
      (ContinuousLinearEquiv.refl ℝ H) (chart x) (b x)
      (mem_chart_source H x) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
      (fun _ hy => hy.1)
    intro z hz
    have hz' : z ∈ (chart x).target := by simp at hz; exact hz
    change b x (s (back x z).1) = z.1
    exact congrArg Prod.fst ((chart x).right_inv hz')

end OMA.SectorProof

theorem OMA.solution : OMA.R_mo_108830_R1.H3 := by
  intro E₀ E₁ F G₀ G₁ _ _ _ _ _ _ _ _ _ _ _ _ s t h
  letI : ChartedSpace (E₀ × E₀) (G₀ × G₀) := prodChartedSpace E₀ G₀ E₀ G₀
  rw [← modelWithCornersSelf_prod] at h
  have hs : Continuous s := continuous_fst.comp h.contMDiff.continuous
  have hid : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) ∞ (id : G₀ → G₀) := contMDiff_id
  have hj : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₀ × E₀) ∞ (fun x : G₀ => (x, x)) := by
    rw [modelWithCornersSelf_prod]
    exact hid.prodMk hid
  refine OMA.SectorProof.sector_manifold s hs
    (fun a => (s a, t a)) (fun b => (b, b)) hj
    (fun _ _ h => congrArg Prod.fst h) h _ ?_
  intro g
  simp [eq_comm]
