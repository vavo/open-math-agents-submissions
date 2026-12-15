import OMAReductions.R_RiemannZetaValues_transcendental_three_R1_H3_R1

-- Step RiemannZetaValues.transcendental_three.R1.H3.R1.H1: hypothesis H1 of reduction RiemannZetaValues.transcendental_three.R1.H3.R1
-- Credit: @vavo

open Finset
open scoped Classical
private noncomputable def visitSet (x : ℝ) (d M N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun n => ∀ i < d, ∃ z : ℤ, |(n : ℝ) * x^i - z| * M ≤ 1

private theorem countReturns (x : ℝ) (d M N : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ M) :
    N + 1 ≤ 2 * M^(d-1) * (visitSet x d M N).card := by
  classical
  let y (n i : ℕ) := (n : ℝ) * x^i
  let box (n : ℕ) (i : Fin (d-1)) : Fin M :=
    ⟨⌊Int.fract (y n (i.val+1)) * M⌋₊, Nat.floor_lt (by positivity) |>.mpr
      (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (y n (i.val+1))) (show (0:ℝ) < M by exact_mod_cast hm))⟩
  have hit (n : ℕ) : ∃ m, box m = box n := ⟨n,rfl⟩
  -- Record each box and the delay since its first visit.
  let first (n : ℕ) := Nat.find (hit n)
  have le (n : ℕ) : first n ≤ n := Nat.find_min' (hit n) rfl
  have same (n : ℕ) : box (first n) = box n := Nat.find_spec (hit n)
  have ret (n : Fin (N+1)) : n.val - first n.val ∈ visitSet x d M N := by
    refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) n.isLt), ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨↑(n.val - first n.val), by simp⟩
    | succ i =>
      let m := first n.val
      let a := y n.val (i+1)
      let b := y m (i+1)
      have eq : ⌊Int.fract b * M⌋₊ = ⌊Int.fract a * M⌋₊ :=
        congrArg Fin.val (congrFun (same n.val) ⟨i, by omega⟩)
      have step (r : ℝ) := Nat.floor_le (show 0 ≤ Int.fract r * M by positivity)
      have up (r : ℝ) := Nat.lt_floor_add_one (Int.fract r * M)
      refine ⟨⌊a⌋ - ⌊b⌋, ?_⟩
      rw [Nat.cast_sub (le _), sub_mul, Int.cast_sub]
      change |a - b - _| * _ ≤ _
      rw [show a - b - (↑⌊a⌋ - ↑⌊b⌋) = Int.fract a - Int.fract b by unfold Int.fract; ring,
        ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), ← abs_mul, sub_mul]
      have h := step b
      have h' := up b
      rw [eq] at h h'
      exact abs_le.mpr ⟨by linarith [step a], by linarith [up a]⟩
  let f (n : Fin (N+1)) : (Fin (d-1) → Fin M) × ↥(visitSet x d M N) :=
    (box n.val, ⟨_,ret n⟩)
  have inj : Function.Injective f := by
    intro n m h
    have e : box n.val = box m.val := congrArg Prod.fst h
    have e' : n.val - first n.val = m.val - first m.val :=
      congrArg (fun p => p.2.val) h
    have l : first n.val ≤ first m.val := Nat.find_min' (hit n.val) ((same m.val).trans e.symm)
    have r : first m.val ≤ first n.val := Nat.find_min' (hit m.val) ((same n.val).trans e)
    exact Fin.ext (by have := le n.val; have := le m.val; omega)
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe] at bound
  rw [mul_assoc]
  omega

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R1_H3_R1.H1 := by
  intro x d M N hd hm
  exact countReturns x d M N hd hm
