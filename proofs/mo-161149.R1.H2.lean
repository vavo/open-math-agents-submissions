import OMAReductions.R_mo_161149_R1

open OMA.S_mo_161149

private lemma pair_sub (x y z : V) : c0 (x - y) z = c0 x z - c0 y z :=
  map_sub (phiOf fun i => if Even i then z (i + 1) else 0) x y

private lemma pair_unit (i : ℕ) (z : V) :
    c0 (Finsupp.single i 1) z = if Even i then z (i+1) else 0 := by
  simp [c0]

theorem OMA.solution : OMA.R_mo_161149_R1.H2 := by
  intro N
  let q := QuotientAddGroup.mk' N.toAddSubgroup
  let e := fun i : ℕ => (Finsupp.single i 1 : V)
  let f := fun i : ℕ => (q (e (2*i)), q (e (2*i+1)))
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  let a := Infinite.natEmbedding (f ⁻¹' {b})
  let u : ℕ → ℕ := fun n => (a n).val
  have hf (n : ℕ) : f (u n) = b := (a n).property
  have inj : Function.Injective u := fun _ _ h => a.injective (Subtype.ext h)
  have h20 : u 2 ≠ u 0 := inj.ne (by decide)
  have h21 : u 2 ≠ u 1 := inj.ne (by decide)
  have h01 : u 0 ≠ u 1 := inj.ne (by decide)
  refine ⟨e (2*u 0) - e (2*u 1), ?_, e (2*u 0+1) - e (2*u 2+1), ?_, ?_⟩
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    change q _ = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.fst ((hf 0).trans (hf 1).symm)
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    change q _ = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.snd ((hf 0).trans (hf 2).symm)
  · unfold e
    simp only [pair_sub, pair_unit]
    simp [Ne.symm h20, Ne.symm h21, Ne.symm h01]
