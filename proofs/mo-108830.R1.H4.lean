import OMAReductions.R_mo_108830_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21aea6579a6fc545b533035390274590383e452c/proofs/mo-108830.lean (via LTS Wiki)
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

open scoped ContDiff Manifold
open Set

namespace OMA.SectorProof

private abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private abbrev Fixed :=
  {p : Circle × Sphere |
    (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
    (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1}

private noncomputable def meridian (t : ℝ) : Sphere :=
  ⟨WithLp.toLp 2 ![Real.sin t, 0, Real.cos t], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hs : ‖WithLp.toLp 2 ![Real.sin t, 0, Real.cos t]‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using Real.sin_sq_add_cos_sq t
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin t, (0 : ℝ), Real.cos t])]⟩

private lemma continuous_meridian : Continuous meridian := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi ?_)
  intro i
  fin_cases i
  · exact Real.continuous_sin
  · exact continuous_const
  · exact Real.continuous_cos

private noncomputable def circleArc (t : ℝ) : Fixed :=
  ⟨(Circle.exp t, meridian 0), by simp [meridian]⟩

private noncomputable def sphereArc (t : ℝ) : Fixed :=
  ⟨(1, meridian t), by simp⟩

private lemma continuous_circleArc : Continuous circleArc :=
  Continuous.subtype_mk (Circle.exp.continuous.prodMk continuous_const) _

private lemma continuous_sphereArc : Continuous sphereArc :=
  Continuous.subtype_mk (continuous_const.prodMk continuous_meridian) _

private def reCoord (p : Fixed) : ℝ := (p.1.1 : ℂ).re
private def imCoord (p : Fixed) : ℝ := (p.1.1 : ℂ).im
private def spCoord (i : Fin 3) (p : Fixed) : ℝ := p.1.2.1 i

private lemma continuous_reCoord : Continuous reCoord :=
  Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private lemma continuous_imCoord : Continuous imCoord :=
  Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private lemma continuous_spCoord (i : Fin 3) : Continuous (spCoord i) :=
  (EuclideanSpace.proj i).continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

private lemma re_circleArc (t : ℝ) : reCoord (circleArc t) = Real.cos t := by
  simp [reCoord, circleArc, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma im_circleArc (t : ℝ) : imCoord (circleArc t) = Real.sin t := by
  simp [imCoord, circleArc, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma circle_sq (p : Fixed) : reCoord p ^ 2 + imCoord p ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (p.1.1 : ℂ)
  rw [Complex.normSq_apply, Circle.norm_coe, one_pow] at h
  simpa [reCoord, imCoord, pow_two] using h

private lemma sphere_sq (p : Fixed) : spCoord 0 p ^ 2 + spCoord 1 p ^ 2 + spCoord 2 p ^ 2 = 1 := by
  have h : ‖p.1.2.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.1.2.2
  have h' : ‖p.1.2.1‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h'
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spCoord] using h'

private lemma axis (p : Fixed) (h : reCoord p < 1) :
    spCoord 0 p = 0 ∧ spCoord 1 p = 0 := by
  have he : (reCoord p - 1) * (spCoord 0 p ^ 2 + spCoord 1 p ^ 2) = 0 := by
    change ((p.1.1 : ℂ).re - 1) * (p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2) = 0
    linear_combination p.1.2.1 0 * p.2.1 + p.1.2.1 1 * p.2.2
  rcases mul_eq_zero.mp he with he | he
  · linarith
  · exact ⟨by nlinarith [sq_nonneg (spCoord 1 p)], by nlinarith [sq_nonneg (spCoord 0 p)]⟩

private lemma small_interval {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (hf : Continuous f) {U : Set X} (hU : IsOpen U) (h0 : f 0 ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ MapsTo f (Icc (-r) r) U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0 h0
  let r := min (1 / 2 : ℝ) (ε / 2)
  have hr : r ≤ ε / 2 := min_le_right _ _
  refine ⟨r, lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma punctured_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ {x}) := by
  let e : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall x r
  have hs (y : E) : y ∈ e.source := by simp [e, OpenPartialHomeomorph.univBall_source]
  have ht : e.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
  have h0 : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have heq : e '' ({0}ᶜ : Set E) = Metric.ball x r \ {x} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨ht ▸ e.map_source (hs z), ?_⟩
      intro he
      exact hz (e.injOn (hs z) (hs 0) (he.trans h0.symm))
    · intro hy
      have hy' : y ∈ e.target := ht.symm ▸ hy.1
      refine ⟨e.symm y, ?_, e.right_inv hy'⟩
      intro he
      exact hy.2 (show y = x by rw [← e.right_inv hy', show e.symm y = 0 from he, h0])
  rw [← heq]
  exact (isPathConnected_compl_singleton_of_one_lt_rank h 0).isConnected.isPreconnected.image e
    (e.continuousOn.mono fun y _ => hs y)


private lemma no_real_chart {X : Type*} [TopologicalSpace X]
    (x : X) (g : Fin 3 → ℝ → X) (hg : ∀ i, Continuous (g i))
    (h0 : ∀ i, g i 0 = x)
    (hne : ∀ i t, t ∈ Ioo (0 : ℝ) 1 → g i t ≠ x)
    (hdisj : ∀ i j, i ≠ j → ∀ t u, t ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
      g i t ≠ g j u) (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 1)))
    (hx : x ∈ e.source) : False := by
  let U : Set ℝ := ⋂ i, (g i) ⁻¹' e.source
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => e.open_source.preimage (hg i)
  have h0U : (0 : ℝ) ∈ U := by simp [U, h0, hx]
  obtain ⟨r, hr, hr₁, hm⟩ := small_interval continuous_id hU h0U
  have hmem (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (-r) r) : g i t ∈ e.source :=
    mem_iInter.mp (hm ht) i
  let v : X → ℝ := fun y => e y 0
  have hv : InjOn v e.source := by
    intro a ha b hb hab
    apply e.injOn ha hb
    ext j
    fin_cases j
    exact hab
  have hc (i : Fin 3) : ContinuousOn (v ∘ g i) (Icc 0 r) :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn e.continuousOn).comp
      (hg i).continuousOn (fun t ht => hmem i t ⟨by linarith [ht.1], ht.2⟩)
  have hrmem : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hvr (i : Fin 3) : v (g i r) ≠ v x :=
    fun h => hne i r ⟨hr, hr₁⟩ (hv (hmem i r hrmem) hx h)
  have clash (i j : Fin 3) (hij : i ≠ j)
      (h : (v x < v (g i r) ∧ v x < v (g j r)) ∨
           (v (g i r) < v x ∧ v (g j r) < v x)) : False := by
    obtain ⟨b, hb₁, hb₂, hb⟩ :
        ∃ b, ((v x < b ∧ b < v (g i r)) ∨ (v (g i r) < b ∧ b < v x)) ∧
          ((v x < b ∧ b < v (g j r)) ∨ (v (g j r) < b ∧ b < v x)) ∧
          b ∈ (v ∘ g i) '' Icc 0 r ∧ b ∈ (v ∘ g j) '' Icc 0 r := by
      have aux (k : Fin 3) {b : ℝ}
          (hb : (v x < b ∧ b < v (g k r)) ∨ (v (g k r) < b ∧ b < v x)) :
          b ∈ (v ∘ g k) '' Icc 0 r := by
        rcases hb with hk | hk
        · apply intermediate_value_Icc hr.le (hc k)
          exact ⟨by simpa [Function.comp_def, h0] using hk.1.le, hk.2.le⟩
        · apply intermediate_value_Icc' hr.le (hc k)
          exact ⟨hk.1.le, by simpa [Function.comp_def, h0] using hk.2.le⟩
      rcases h with h | h
      · obtain ⟨b, hb₁, hb₂⟩ := exists_between (lt_min h.1 h.2)
        refine ⟨b, Or.inl ⟨hb₁, hb₂.trans_le (min_le_left _ _)⟩,
          Or.inl ⟨hb₁, hb₂.trans_le (min_le_right _ _)⟩, ?_, ?_⟩
        · exact aux i (Or.inl ⟨hb₁, hb₂.trans_le (min_le_left _ _)⟩)
        · exact aux j (Or.inl ⟨hb₁, hb₂.trans_le (min_le_right _ _)⟩)
      · obtain ⟨b, hb₁, hb₂⟩ := exists_between (max_lt h.1 h.2)
        refine ⟨b, Or.inr ⟨(le_max_left _ _).trans_lt hb₁, hb₂⟩,
          Or.inr ⟨(le_max_right _ _).trans_lt hb₁, hb₂⟩, ?_, ?_⟩
        · exact aux i (Or.inr ⟨(le_max_left _ _).trans_lt hb₁, hb₂⟩)
        · exact aux j (Or.inr ⟨(le_max_right _ _).trans_lt hb₁, hb₂⟩)
    obtain ⟨t, ht, ht'⟩ := hb.1
    obtain ⟨u, hu, hu'⟩ := hb.2
    have pos (k : Fin 3) (a : ℝ) (ha : a ∈ Icc 0 r)
        (he : (v ∘ g k) a = b) (hb : v x ≠ b) : a ∈ Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne ha.1 ?_, ha.2.trans_lt hr₁⟩
      intro hh
      subst a
      exact hb (by simpa [Function.comp_def, h0] using he)
    have hbx : v x ≠ b := by rcases hb₁ with h | h <;> linarith [h.1, h.2]
    exact hdisj i j hij t u (pos i t ht ht' hbx) (pos j u hu hu' hbx)
      (hv (hmem i t ⟨by linarith [ht.1], ht.2⟩)
        (hmem j u ⟨by linarith [hu.1], hu.2⟩) (ht'.trans hu'.symm))
  rcases lt_or_gt_of_ne (hvr 0) with h₀ | h₀ <;>
    rcases lt_or_gt_of_ne (hvr 1) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hvr 2) with h₂ | h₂
  all_goals first
    | exact clash 0 1 (by decide) (Or.inl ⟨h₀, h₁⟩)
    | exact clash 0 1 (by decide) (Or.inr ⟨h₀, h₁⟩)
    | exact clash 0 2 (by decide) (Or.inl ⟨h₀, h₂⟩)
    | exact clash 0 2 (by decide) (Or.inr ⟨h₀, h₂⟩)
    | exact clash 1 2 (by decide) (Or.inl ⟨h₁, h₂⟩)
    | exact clash 1 2 (by decide) (Or.inr ⟨h₁, h₂⟩)


private lemma no_one_dimensional (e : OpenPartialHomeomorph Fixed (EuclideanSpace ℝ (Fin 1)))
    (hx : circleArc 0 ∈ e.source) : False := by
  let g : Fin 3 → ℝ → Fixed := ![circleArc, fun t => circleArc (-t), sphereArc]
  let x := circleArc 0
  have h0 : ∀ i, g i 0 = x := by
    intro i
    fin_cases i
    · rfl
    · simp [g, x]
    · apply Subtype.ext
      simp [g, x, circleArc, sphereArc]
  have sg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.two_le_pi])
  have him₀ (t : ℝ) : imCoord (g 0 t) = Real.sin t := im_circleArc t
  have him₁ (t : ℝ) : imCoord (g 1 t) = -Real.sin t := by
    change imCoord (circleArc (-t)) = _
    rw [im_circleArc, Real.sin_neg]
  have him₂ (t : ℝ) : imCoord (g 2 t) = 0 := by simp [g, imCoord, sphereArc]
  have hsp₂ (t : ℝ) : spCoord 0 (g 2 t) = Real.sin t := rfl
  have hxsp : spCoord 0 x = 0 := by simp [x, spCoord, circleArc, meridian]
  have hxim : imCoord x = 0 := by simp [x, im_circleArc]
  apply no_real_chart x g ?_ h0 ?_ ?_ e hx
  · intro i
    fin_cases i
    · exact continuous_circleArc
    · exact continuous_circleArc.comp continuous_neg
    · exact continuous_sphereArc
  · intro i t ht he
    have hs := sg t ht
    have hi := congrArg imCoord he
    have hj := congrArg (spCoord 0) he
    fin_cases i
    · change imCoord (g 0 t) = imCoord x at hi
      rw [him₀, hxim] at hi
      linarith
    · change imCoord (g 1 t) = imCoord x at hi
      rw [him₁, hxim] at hi
      linarith
    · change spCoord 0 (g 2 t) = spCoord 0 x at hj
      rw [hsp₂, hxsp] at hj
      linarith
  · intro i j hij t u ht hu he
    have hi := congrArg imCoord he
    have hs := sg t ht
    have hs' := sg u hu
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    · change imCoord (g 0 t) = imCoord (g 1 u) at hi
      rw [him₀, him₁] at hi
      linarith
    · change imCoord (g 0 t) = imCoord (g 2 u) at hi
      rw [him₀, him₂] at hi
      linarith
    · change imCoord (g 1 t) = imCoord (g 0 u) at hi
      rw [him₁, him₀] at hi
      linarith
    · change imCoord (g 1 t) = imCoord (g 2 u) at hi
      rw [him₁, him₂] at hi
      linarith
    · change imCoord (g 2 t) = imCoord (g 0 u) at hi
      rw [him₂, him₀] at hi
      linarith
    · change imCoord (g 2 t) = imCoord (g 1 u) at hi
      rw [him₂, him₁] at hi
      linarith


private def sep (p : Fixed) := reCoord p - spCoord 2 p

private lemma sep_zero (p : Fixed) (hr : 0 < reCoord p) (he : sep p = 0) :
    p = circleArc 0 := by
  have hz : reCoord p = spCoord 2 p := sub_eq_zero.mp he
  have hc := circle_sq p
  have hs := sphere_sq p
  have hreal : reCoord p = 1 := by
    by_contra hn
    have ht : reCoord p < 1 := by apply lt_of_le_of_ne _ hn; nlinarith [sq_nonneg (imCoord p)]
    obtain ⟨hx, hy⟩ := axis p ht
    rw [hx, hy, ← hz] at hs
    nlinarith
  have hthird := hz.symm.trans hreal
  rw [hthird] at hs
  have hx : spCoord 0 p = 0 := by nlinarith [sq_nonneg (spCoord 1 p)]
  have hy : spCoord 1 p = 0 := by nlinarith [sq_nonneg (spCoord 0 p)]
  have him : imCoord p = 0 := by rw [hreal] at hc; nlinarith
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Complex.ext
    · change reCoord p = reCoord (circleArc 0)
      rwa [re_circleArc, Real.cos_zero]
    · change imCoord p = imCoord (circleArc 0)
      rwa [im_circleArc, Real.sin_zero]
  · apply Subtype.ext
    ext i
    fin_cases i
    · simpa [circleArc, meridian, spCoord] using hx
    · simpa [circleArc, meridian, spCoord] using hy
    · simpa [circleArc, meridian, spCoord] using hthird


private lemma signs {U : Set Fixed} (hU : IsOpen U) (hx : circleArc 0 ∈ U) :
    (∃ a ∈ U, sep a < 0) ∧ ∃ b ∈ U, 0 < sep b := by
  have lt (t : ℝ) (h : 0 < t) (k : t < 1) : Real.cos t < 1 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.two_le_pi])
    nlinarith [Real.sin_sq_add_cos_sq t]
  constructor
  · obtain ⟨r, hr, hk, hm⟩ := small_interval continuous_circleArc hU hx
    refine ⟨circleArc r, hm (show r ∈ Icc (-r) r from ⟨by linarith, le_rfl⟩), ?_⟩
    rw [sep, re_circleArc, sub_neg]
    simpa [circleArc, spCoord, meridian, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] using lt r hr hk
  · have h : sphereArc 0 = circleArc 0 := by apply Subtype.ext; simp [sphereArc, circleArc]
    obtain ⟨r, hr, hk, hm⟩ := small_interval continuous_sphereArc hU (h.symm ▸ hx : sphereArc 0 ∈ U)
    refine ⟨sphereArc r, hm (show r ∈ Icc (-r) r from ⟨by linarith, le_rfl⟩), sub_pos.mpr ?_⟩
    simpa [sphereArc, reCoord, spCoord, meridian, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] using lt r hr hk

private lemma obstruct (d : ℕ) (e : OpenPartialHomeomorph Fixed (EuclideanSpace ℝ (Fin d)))
    (hx : circleArc 0 ∈ e.source) : False := by
  let x := circleArc 0
  have hxim : sep x = 0 := by
    simp [sep, x, spCoord, circleArc, meridian, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, reCoord]
  rcases Nat.lt_trichotomy d 1 with hd | rfl | hd
  · have hd0 : d = 0 := by omega
    subst d
    obtain ⟨⟨a, ha, hneg⟩, _⟩ := signs e.open_source hx
    have he : a = x := e.injOn ha hx (Subsingleton.elim _ _)
    rw [he, hxim] at hneg
    exact lt_irrefl _ hneg
  · exact no_one_dimensional e hx
  · let U : Set Fixed := {y | 0 < reCoord y}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_reCoord
    have hxU : x ∈ U := by change 0 < reCoord (circleArc 0); simp [re_circleArc]
    have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
    have hxV : e x ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv (show x ∈ e.source from hx)] using hxU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (e x) hxV
    let W : Set Fixed := e.source ∩ e ⁻¹' Metric.ball (e x) r
    have hW : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
    have hxW : x ∈ W := ⟨hx, Metric.mem_ball_self hr⟩
    obtain ⟨⟨a, ha, hima⟩, b, hb, himb⟩ := signs hW hxW
    have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hd
    let T : Set Fixed := e.symm '' (Metric.ball (e x) r \ {e x})
    have hT : IsPreconnected T := (punctured_ball hdim (e x) hr).image e.symm
      (e.symm.continuousOn.mono fun y hy => (hball hy.1).1)
    have hinc (y : Fixed) (hy : y ∈ W) (hne : y ≠ x) : y ∈ T := by
      exact ⟨e y, ⟨hy.2, fun he => hne (e.injOn hy.1 hx he)⟩, e.left_inv hy.1⟩
    have haT : a ∈ T := hinc a ha (by intro h; rw [h, hxim] at hima; linarith)
    have hbT : b ∈ T := hinc b hb (by intro h; rw [h, hxim] at himb; linarith)
    obtain ⟨y, hyT, hy⟩ := hT.intermediate_value haT hbT (continuous_reCoord.sub (continuous_spCoord 2)).continuousOn
      (show (0 : ℝ) ∈ Icc (sep a) (sep b) from ⟨hima.le, himb.le⟩)
    obtain ⟨z, hz, rfl⟩ := hyT
    have hzV := hball hz.1
    have hyU : e.symm z ∈ U := hzV.2
    have he := sep_zero (e.symm z) hyU hy
    exact hz.2 ((e.right_inv hzV.1).symm.trans (congrArg e he))


end OMA.SectorProof

open OMA.SectorProof in
theorem OMA.solution : OMA.R_mo_108830_R1.H4 := by
  classical
  refine ⟨circleArc 0, by simp [circleArc], by simp [circleArc, meridian], by simp [circleArc, meridian], ?_⟩
  intro d U V hU hx hV h
  obtain ⟨f⟩ := h
  letI : Nonempty U := ⟨⟨_, hx⟩⟩
  letI : Nonempty V := ⟨f ⟨_, hx⟩⟩
  let i := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let j := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  apply obstruct d (i.symm.trans (f.toOpenPartialHomeomorph.trans j))
  exact ⟨⟨⟨_, hx⟩, Set.mem_univ _, rfl⟩, Set.mem_univ _, Set.mem_univ _⟩
