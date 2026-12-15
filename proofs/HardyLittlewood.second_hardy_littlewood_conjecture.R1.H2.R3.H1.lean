import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R3.H1: hypothesis H1 of reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R3
-- Credit: @vavo

import Mathlib

open scoped Nat.Prime

-- Each byte stores a prefix count. Both tables are checked below.
private def survivors (j : ℕ) : ℕ := (0x4e4e4e4d4d4d4d4c4c4c4c4c4c4b4b4b4b4b4b4b4b4a4a4a4a4949484848484747464646464545454545454545444444444444434343434242424242424141404040403f3f3f3f3f3f3e3e3d3d3d3d3d3d3c3c3c3c3c3c3b3b3b3b3a3a3939393938383838383837373636363636363535353534343333333332323131313131313131313130302f2f2f2f2f2f2f2f2f2f2e2e2d2d2d2d2c2c2b2b2b2b2a2a2a2a2a2a2929282828282828272727272626252525252424242424242323232323232222212121212121202020201f1f1e1e1e1e1e1e1d1d1d1d1c1c1c1c1c1c1b1b1b1b1b1b1b1b1a1a1a1a1919181818181717161616161515151515151515141414141414131313131212121212121111101010100f0f0f0f0f0f0e0e0d0d0d0d0d0d0c0c0c0c0c0c0b0b0b0b0a0a0909090908080808080807070606060606060505050504040303030302020101010101010101010100 >>> (8*j)) % 256
private def primes (j : ℕ) : ℕ := (0x202020201f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1b1b1b1b1a1a1919191918181818181818181717171717171616161615151515151514141313131312121212121211111010101010100f0f0f0f0f0f0e0e0e0e0d0d0c0c0c0c0b0b0b0b0b0b0a0a0909000000000000000000000000000000000000000000000000000000 >>> (8*j)) % 256
private def good (i : ℕ) : Prop :=
  (i+1) % 2 ≠ 0 ∧ (i+1) % 3 ≠ 0 ∧ (i+1) % 5 ≠ 0 ∧ (i+1) % 7 ≠ 0

private instance (i : ℕ) : Decidable (good i) := by unfold good; infer_instance

set_option maxRecDepth 10000 in
private theorem prefix_eq (j : ℕ) (hj : j ≤ 343) : survivors j = Nat.count good j := by
  have cert : (List.range 343).all (fun i =>
      decide (survivors (i+1) = survivors i + if good i then 1 else 0)) = true := by
    decide +kernel
  induction j with
  | zero => decide +kernel
  | succ i ih =>
    rw [Nat.count_succ, ← ih (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp cert i (List.mem_range.mpr (by omega)))

set_option maxRecDepth 10000 in
private theorem piTable : (List.range 108).all (fun i =>
    decide (primes (i+27) = π (i+27))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem wheel : (List.range 210).all (fun r => (List.range 108).all fun i =>
    decide (survivors (r+(i+27)) ≤ survivors r + primes (i+27))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3.H1 := by
  intro r hr y hy hu
  have hi : y-27 ∈ List.range 108 := List.mem_range.mpr (by omega)
  have hp := of_decide_eq_true (List.all_eq_true.mp piTable (y-27) hi)
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp wheel r
    (List.mem_range.mpr hr)) (y-27) hi)
  rw [Nat.sub_add_cancel hy] at hp h
  rw [prefix_eq (r+y) (by omega), prefix_eq r (by omega), hp, Nat.count_add] at h
  exact Nat.le_of_add_le_add_left h
