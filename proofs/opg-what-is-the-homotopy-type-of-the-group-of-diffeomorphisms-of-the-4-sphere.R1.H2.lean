import OMAReductions.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1

-- Step opg-what-is-the-homotopy-type-of-the-group-of-diffeomorphisms-of-the-4-sphere.R1.H2: hypothesis H2 of reduction opg-what-is-the-homotopy-type-of-the-group-of-diffeomorphisms-of-the-4-sphere.R1
-- Credit: @vavo

open scoped ContDiff
open FormalMultilinearSeries

private lemma familyComp {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : X → FormalMultilinearSeries ℝ E E)
    (hp : ∀ n, Continuous fun x => p x n)
    (hq : ∀ n, Continuous fun x => q x n) (k : ℕ) :
    Continuous fun x => (p x).taylorComp (q x) k := by
  unfold FormalMultilinearSeries.taylorComp
  apply continuous_finsetSum
  intro c _
  exact ((c.compAlongOrderedFinpartitionL ℝ E E E).continuous.comp (hp c.length)).eval
    (continuous_pi fun i => hq (c.partSize i))

open OMA.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere

private noncomputable def product (a b : RelativeDiffeomorphism) : RelativeDiffeomorphism where
  equiv := b.equiv.trans a.equiv
  smooth := a.smooth.comp b.smooth
  smoothInverse := b.smoothInverse.comp a.smoothInverse
  fixesCollar := by
    obtain ⟨r,hr,hr',ha⟩ := a.fixesCollar
    obtain ⟨s,hs,hs',hb⟩ := b.fixesCollar
    refine ⟨max r s,lt_max_of_lt_left hr,max_lt hr' hs',?_⟩
    intro x hx
    rw [Equiv.trans_apply,hb x (max_le_iff.mp hx).2,ha x (max_le_iff.mp hx).1]

private lemma diskMap (a : RelativeDiffeomorphism) (x : Disk) :
    a.equiv x ∈ Metric.closedBall (0 : Space) 1 := by
  obtain ⟨r,_,hr,h⟩ := a.fixesCollar
  by_contra he
  have hx : 1 < ‖a.equiv x‖ := by simpa [Metric.mem_closedBall] using he
  have eq := a.equiv.injective (h (a.equiv x) (hr.trans hx).le)
  exact he (eq.symm ▸ x.property)

theorem OMA.solution : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1.H2 := by
  intro p q hp hq
  refine ⟨fun u => product (p u.1) (q u.2),?_,fun _ _ _ => rfl⟩
  intro k
  let T := (Interval × Interval) × Disk
  let g := fun u : T => (q u.1.2).equiv
  let f := fun u : T => (p u.1.1).equiv
  have hinner (n : ℕ) : Continuous fun u : T => ftaylorSeries ℝ (g u) u.2.val n :=
    (hq n).comp (continuous_fst.snd.prodMk continuous_snd)
  have hval : Continuous fun u : T => g u u.2.val := by
    have h := (hinner 0).eval (continuous_const (y := (0 : Fin 0 → Space)))
    simpa [ftaylorSeries, iteratedFDeriv_zero_apply] using h
  let y := fun u : T => (⟨g u u.2.val,diskMap (q u.1.2) u.2⟩ : Disk)
  have hy : Continuous y := hval.subtype_mk _
  have houter (n : ℕ) : Continuous fun u : T => ftaylorSeries ℝ (f u) (y u).val n :=
    (hp n).comp (continuous_fst.fst.prodMk hy)
  refine (familyComp _ _ houter hinner k).congr ?_
  intro u
  exact (iteratedFDeriv_comp (x := u.2.val) (p u.1.1).smooth.contDiffAt
    (q u.1.2).smooth.contDiffAt (i := k) (WithTop.coe_le_coe.mpr le_top)).symm
