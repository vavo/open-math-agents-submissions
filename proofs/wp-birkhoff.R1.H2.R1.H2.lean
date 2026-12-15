import OMAReductions.R_wp_birkhoff_R1_H2_R1

-- Step wp-birkhoff.R1.H2.R1.H2: hypothesis H2 of reduction wp-birkhoff.R1.H2.R1
-- Credit: @vavo

open Set Metric Filter Topology

namespace EllipseGerm

private abbrev V := EuclideanSpace ℝ (Fin 2)

private lemma smooth (A : V ≃ᵃ[ℝ] V) : ContDiff ℝ ⊤ A :=
  (AffineEquiv.toContinuousAffineEquiv A).toContinuousAffineMap.contDiff

private lemma boundary (A : V ≃ᵃ[ℝ] V) :
    frontier (A '' closedBall 0 1) = A '' sphere 0 1 := by
  rw [← frontier_closedBall' (0 : V) 1]
  exact ((AffineEquiv.toContinuousAffineEquiv A).toHomeomorph.image_frontier _).symm

private lemma boundary_germ {A B : V ≃ᵃ[ℝ] V} {x : V}
    (h : ∀ᶠ y in 𝓝 x, y ∈ A '' closedBall 0 1 ↔ y ∈ B '' closedBall 0 1) :
    ∀ᶠ y in 𝓝 x, y ∈ A '' sphere 0 1 ↔ y ∈ B '' sphere 0 1 := by
  have cl (C : V ≃ᵃ[ℝ] V) : IsClosed (C '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image (smooth C).continuous).isClosed
  rw [← boundary, ← boundary, (cl A).frontier_eq, (cl B).frontier_eq]
  filter_upwards [h.eventually_nhds] with y hy
  have e : (A '' closedBall 0 1) =ᶠ[𝓝 y] (B '' closedBall 0 1) :=
    hy.mono fun _ he => propext he
  exact and_congr hy.self_of_nhds (not_congr e.mem_interior_iff)

-- Normalizing turns an arc on the circle into an open cone in the punctured plane.
private lemma extend_arc (A B : V ≃ᵃ[ℝ] V) (x : V) (hx : x ∈ A '' sphere 0 1)
    (h : ∀ᶠ y in 𝓝 x, y ∈ A '' sphere 0 1 ↔ y ∈ B '' sphere 0 1) :
    A '' sphere 0 1 ⊆ B '' sphere 0 1 := by
  let U : Set V := {0}ᶜ
  let P : V → V := fun v => ‖v‖⁻¹ • v
  have hp (v : V) (hv : v ∈ U) : ContDiffAt ℝ ⊤ P v := by
    have hn : v ≠ 0 := hv
    have d : ContDiffAt ℝ ⊤ (id : V → V) v := contDiffAt_id
    exact ((d.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul d
  have unit (v : V) (hv : v ∈ U) : P v ∈ sphere (0 : V) 1 := by
    simpa [P, mem_sphere, norm_smul, Real.norm_eq_abs] using
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (show v ≠ 0 from hv))
  have fix (v : V) (hv : v ∈ sphere (0 : V) 1) : v ∈ U ∧ P v = v := by
    have e : ‖v‖ = 1 := by simpa [mem_sphere] using hv
    exact ⟨show v ≠ 0 by intro hh; simp [hh] at e, by simp [P,e]⟩
  let F : V → ℝ := fun v => ‖B.symm (A (P v))‖ ^ 2
  have an : AnalyticOnNhd ℝ F U := by
    intro v hv
    exact (((smooth B.symm).contDiffAt.comp v
      ((smooth A).contDiffAt.comp v (hp v hv))).norm_sq ℝ).analyticAt
  have conn : IsConnected U := by
    apply isConnected_compl_singleton_of_one_lt_rank
    rw [← Module.finrank_eq_rank]
    simp [V]
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨hu0, pu⟩ := fix u hu
  have near : F =ᶠ[𝓝 u] (fun _ => (1 : ℝ)) := by
    have ht : Tendsto (fun v => A (P v)) (𝓝 u) (𝓝 (A u)) := by
      simpa only [pu, Function.comp_def] using
        ((smooth A).continuous.continuousAt.comp (hp u hu0).continuousAt).tendsto
    filter_upwards [ht.eventually h, isClosed_singleton.isOpen_compl.mem_nhds hu0] with v he hv
    obtain ⟨z,hz,eq⟩ := he.mp ⟨_, unit v hv, rfl⟩
    simp only [F, ← eq, B.symm_apply_apply]
    rw [show ‖z‖ = 1 by simpa [mem_sphere] using hz, one_pow]
  have eq := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn.isPreconnected hu0 near
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨hv0,pv⟩ := fix v hv
  have norm : ‖B.symm (A v)‖ ^ 2 = 1 := by simpa only [F,pv] using eq hv0
  refine ⟨B.symm (A v), ?_, B.apply_symm_apply _⟩
  rw [mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (B.symm (A v))]

end EllipseGerm

open EllipseGerm in
theorem OMA.solution : OMA.R_wp_birkhoff_R1_H2_R1.H2 := by
  intro A B x hx h
  rw [boundary] at hx
  have germ := boundary_germ h
  have eq := Set.Subset.antisymm (extend_arc A B x hx germ)
    (extend_arc B A x (germ.self_of_nhds.mp hx) (germ.mono fun _ he => he.symm))
  have hull (C : V ≃ᵃ[ℝ] V) : C '' closedBall 0 1 = convexHull ℝ (C '' sphere 0 1) := by
    rw [← convexHull_sphere_eq_closedBall (0 : V) (by norm_num : (0 : ℝ) ≤ 1)]
    exact C.toAffineMap.image_convexHull _
  rw [hull A, hull B, eq]
