import OMAStatements.S_mo_234844

open OMA.S_mo_234844 MeasureTheory Set Filter
open scoped Topology

/-- Matching fields on the open overlap preserves their first derivatives
on each piece. Thus every pair at a common collar state can be realized
by an admissible global field. -/
theorem OMA.solution : type_of% @OMA.S_mo_234844.main := by
  classical
  intro n L D₁ D₂ U V B g hD₁ hD₂ disjoint hU hV cover inU inV
  let A := {u : Space n → ℝ | ContDiff ℝ 1 u ∧ EqOn u g B}
  let J₁ := energy L D₁
  let J₂ := energy L D₂
  let J := energy L (D₁ ∪ D₂)
  let S (u : Space n → ℝ) := {v ∈ A | EqOn v u (U ∩ V)}
  let W (u : Space n → ℝ) := sInf (J₂ '' S u)
  change A.Nonempty →
    (∀ u ∈ A, IntegrableOn (fun x => L x (u x) (fderiv ℝ u x)) (D₁ ∪ D₂)) →
    BddBelow (J '' A) → _
  intro nonempty integrable bounded
  have splitEnergy (u : Space n → ℝ) (hu : u ∈ A) : J u = J₁ u + J₂ u := by
    have hi := integrable u hu
    exact setIntegral_union disjoint hD₂
      (hi.mono_set subset_union_left) (hi.mono_set subset_union_right)
  have localEnergy {D G : Set (Space n)} (hD : MeasurableSet D) (hG : IsOpen G)
      (inside : D ⊆ G) {u v : Space n → ℝ} (equal : EqOn u v G) :
      energy L D u = energy L D v := by
    apply setIntegral_congr_fun hD
    intro x hx
    have atx : u =ᶠ[𝓝 x] v := by
      filter_upwards [hG.mem_nhds (inside hx)] with y hy using equal hy
    change L x (u x) (fderiv ℝ u x) = L x (v x) (fderiv ℝ v x)
    rw [equal (inside hx), atx.fderiv_eq]
  have glue {u v : Space n → ℝ} (hu : u ∈ A) (hv : v ∈ S u) :
      ∃ z ∈ A, J z = J₁ u + J₂ v := by
    let z := U.piecewise u v
    have zu : EqOn z u U := U.piecewise_eqOn u v
    have zv : EqOn z v V := by
      intro x hx
      by_cases xu : x ∈ U
      · exact (zu xu).trans (hv.2 ⟨xu, hx⟩).symm
      · exact piecewise_eq_of_notMem U u v xu
    have smooth : ContDiff ℝ 1 z :=
      contDiff_of_contDiffOn_union_of_isOpen (hu.1.contDiffOn.congr zu)
        (hv.1.1.contDiffOn.congr zv) cover hU hV
    have data : EqOn z g B := by
      intro x hx
      by_cases xu : x ∈ U
      · exact (zu xu).trans (hu.2 hx)
      · exact (piecewise_eq_of_notMem U u v xu).trans (hv.1.2 hx)
    have hz : z ∈ A := ⟨smooth, data⟩
    refine ⟨z, hz, ?_⟩
    exact (splitEnergy z hz).trans
      (congrArg₂ (· + ·) (localEnergy hD₁ hU inU zu) (localEnergy hD₂ hV inV zv))
  let I := sInf (J '' A)
  have lower (u : Space n → ℝ) (hu : u ∈ A) : I ≤ J u :=
    csInf_le bounded ⟨u, hu, rfl⟩
  have nonemptySlice (u : Space n → ℝ) (hu : u ∈ A) : (J₂ '' S u).Nonempty :=
    ⟨J₂ u, u, ⟨hu, fun _ _ => rfl⟩, rfl⟩
  have sliceLower (u : Space n → ℝ) (hu : u ∈ A) : ∀ b ∈ J₂ '' S u, I - J₁ u ≤ b := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, eq⟩ := glue hu hv
    have := lower z hz
    linarith
  have costLe (u : Space n → ℝ) (hu : u ∈ A) : J₁ u + W u ≤ J u := by
    have bound : W u ≤ J₂ u := csInf_le ⟨I - J₁ u, sliceLower u hu⟩
      ⟨u, ⟨hu, fun _ _ => rfl⟩, rfl⟩
    rw [splitEnergy u hu]
    linarith
  have costBound (u : Space n → ℝ) (hu : u ∈ A) : I ≤ J₁ u + W u := by
    have bound : I - J₁ u ≤ W u := le_csInf (nonemptySlice u hu) (sliceLower u hu)
    linarith
  let costs := (fun u => J₁ u + W u) '' A
  have costBelow : BddBelow costs := ⟨I, by rintro _ ⟨u, hu, rfl⟩; exact costBound u hu⟩
  change I = sInf costs ∧ _
  constructor
  · refine le_antisymm (le_csInf (nonempty.image _) (by rintro _ ⟨u, hu, rfl⟩; exact costBound u hu)) ?_
    refine le_csInf (nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le costBelow ⟨u, hu, rfl⟩).trans (costLe u hu)
  · intro u hu minimum
    have optimal : J u ≤ I := le_csInf (nonempty.image _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact minimum z hz)
    have split := splitEnergy u hu
    have low := costBound u hu
    have high := costLe u hu
    linarith
