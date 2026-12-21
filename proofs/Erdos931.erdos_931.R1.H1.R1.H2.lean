import OMAReductions.R_Erdos931_erdos_931_R1_H1_R1
import Mathlib

-- Converse calculation from @ivillar’s proof of the parent step in #30792.
open Finset

theorem OMA.solution : OMA.R_Erdos931_erdos_931_R1_H1_R1.H2 := by
  intro k₁ k₂ n₁ n₂ hk₂ hk₁ hsep
  rintro ⟨rfl, rfl, hE⟩
  have h720 : ∏ j ∈ Icc 1 3, (7 + j) = 720 := by decide
  have hpf : Nat.primeFactors 720 = {2, 3, 5} := by
    rw [← Nat.toFinset_factors]; simp [Nat.primeFactorsList_ofNat]
  rw [h720, hpf]
  refine ⟨?_, by decide⟩
  have : n₁ ≤ 3 := by omega
  have : k₁ ≤ 6 := by omega
  interval_cases n₁ <;> interval_cases k₁ <;> (try omega) <;>
    (rw [← Nat.toFinset_factors]; simp [Finset.prod_Icc_succ_top, Nat.primeFactorsList_ofNat])
