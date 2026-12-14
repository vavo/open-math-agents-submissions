import OMAReductions.R_mo_161149_R1

open OMA.S_mo_161149

theorem OMA.solution : OMA.R_mo_161149_R1.H4 := by
  intro f
  let s := fun i => f (Finsupp.single i 1)
  refine ⟨s, fun x => ?_⟩
  change phiOf s x = f x
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a x _ ha ih =>
    have h : a = 1 := (show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) a ha
    subst a
    rw [map_add, map_add, ih]
    congr 1
    change (Finsupp.single i (1 : ZMod 2)).sum (fun j a => a * s j) = s i
    simp
