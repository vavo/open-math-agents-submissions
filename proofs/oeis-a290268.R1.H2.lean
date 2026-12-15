import OMAReductions.R_oeis_a290268_R1

-- Boundary argument adapted from @i-qedaudit, reductions/oeis-a290268.R2.lean
-- (blob 3601bc980f61b13999a7076f5358cda48b48807a, notes #958174 and #962963).
-- This version uses the falling difference identity in R1 by @balacccpbule-ux
-- (PR #180486), with the step-two identity also discussed by @7fff-zip.
-- See the ProveIt derivative-term-count report, Part 3, by Vladimir Reshetnikov
-- and the ProveIt contributors, cited in R2.

open Polynomial Finset OMA.S_oeis_a290268
open scoped fwdDiff

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a290268_R1.H2 := by
  classical
  let mix : ℕ → ℚ[X] → ℚ[X] → ℚ[X] := Nat.rec (fun _ _ => 1)
    (fun _ prev a b => a * prev (a-1) b + b * prev a (b+1))
  have mixZ (a b : ℚ[X]) : mix 0 a b = 1 := rfl
  have mixS (n : ℕ) (a b : ℚ[X]) :
      mix (n+1) a b = a*mix n (a-1) b + b*mix n a (b+1) := rfl
  have mix_one (a b : ℚ[X]) : mix 1 a b = a + b := by simp [mixZ, mixS]
  have mix_shift_down (n : ℕ) (a b : ℚ[X]) :
      mix (n+1) (a+1) b = mix (n+1) a b + (n+1 : ℕ) * mix n a b := by
    induction n generalizing a b with
    | zero => simp [mixZ, mixS]; ring
    | succ n ih =>
      have h₁ := ih (a-1) b
      have h₂ := ih a (b+1)
      simp only [sub_add_cancel] at h₁
      change (a+1) * mix (n+1) (a+1-1) b + b * mix (n+1) (a+1) (b+1) =
        (a * mix (n+1) (a-1) b + b * mix (n+1) a (b+1)) +
          ((n+1+1 : ℕ) : ℚ[X]) * mix (n+1) a b
      rw [add_sub_cancel_right]
      have h₃ := (show mix (n+1) a b = _ from rfl :
        mix (n+1) a b = a * mix n (a-1) b + b * mix n a (b+1))
      push_cast at h₁ h₂ ⊢
      linear_combination a * h₁ + b * h₂ - (n+1 : ℚ[X]) * h₃
  have mix_shift_up (n : ℕ) (a b : ℚ[X]) :
      mix (n+1) a (b+1) = mix (n+1) a b + (n+1 : ℕ) * mix n a (b+1) := by
    induction n generalizing a b with
    | zero => simp [mixZ, mixS]; ring
    | succ n ih =>
      have h₁ := ih (a-1) b
      have h₂ := ih a (b+1)
      change a * mix (n+1) (a-1) (b+1) + (b+1) * mix (n+1) a (b+1+1) =
        (a * mix (n+1) (a-1) b + b * mix (n+1) a (b+1)) +
          ((n+1+1 : ℕ) : ℚ[X]) * mix (n+1) a (b+1)
      have h₃ := (show mix (n+1) a (b+1) = _ from rfl :
        mix (n+1) a (b+1) = a * mix n (a-1) (b+1) + (b+1) * mix n a (b+1+1))
      push_cast at h₁ h₂ ⊢
      linear_combination a * h₁ + (b+1) * h₂ - (n+1 : ℚ[X]) * h₃
  have mix_recurrence (n : ℕ) (a b : ℚ[X]) :
      mix (n+2) a b = (a+b) * mix (n+1) a b +
        (n+1 : ℕ) * (b-a+n) * mix n a b := by
    have h₁ := mix_shift_down n (a-1) b
    have h₂ := mix_shift_up n a b
    simp only [sub_add_cancel] at h₁
    have hs : b * mix n a (b+1) - a * mix n (a-1) b =
        (b-a+n) * mix n a b := by
      cases n with
      | zero => simp [mixZ, mixS]
      | succ t =>
        have u := mix_shift_down t (a-1) b
        have v := mix_shift_up t a b
        simp only [sub_add_cancel] at u
        have w := (show mix (t+1) a b = _ from rfl :
          mix (t+1) a b = a * mix t (a-1) b + b * mix t a (b+1))
        push_cast at u v ⊢
        linear_combination a * u + b * v - (t+1 : ℚ[X]) * w
    change a * mix (n+1) (a-1) b + b * mix (n+1) a (b+1) = _
    linear_combination -a * h₁ + b * h₂ + ((n+1 : ℕ) : ℚ[X]) * hs
  let falling (n : ℕ) (z : ℚ[X]) : ℚ[X] := ∏ i ∈ range n, (z - C (i : ℚ))
  have falling_zero (z : ℚ[X]) : falling 0 z = 1 := by simp [falling]
  have falling_succ (n : ℕ) (z : ℚ[X]) :
      falling (n+1) z = (z - (n : ℚ[X])) * falling n z := by
    simp [falling, prod_range_succ, mul_comm]
  have falling_shift (n : ℕ) (z : ℚ[X]) :
      falling (n+1) (z+1) = (z+1) * falling n z := by
    induction n with
    | zero => simp [falling]
    | succ n ih =>
      rw [falling_succ (n+1), ih, falling_succ]
      push_cast
      ring
  have falling_one_diff (n : ℕ) (z : ℚ[X]) :
      falling (n+1) (z+1) - falling (n+1) z = (n+1 : ℕ) * falling n z := by
    rw [falling_shift, falling_succ]
    push_cast
    ring
  have falling_two_diff (n : ℕ) :
      fwdDiff (2:ℚ[X]) (falling (n+1)) =
        fun z : ℚ[X] => ((n+1 : ℕ) : ℚ[X]) * (falling n (z+1) + falling n z) := by
    funext z
    change falling (n+1) (z+2) - falling (n+1) z = _
    rw [show z+2 = z+1+1 by ring]
    linear_combination falling_one_diff n (z+1) + falling_one_diff n z
  have iter_shift_sum (k : ℕ) (s : ℚ[X]) (f : ℚ[X] → ℚ[X]) (z : ℚ[X]) :
      (fwdDiff (2:ℚ[X]))^[k] (fun t => s * (f (t+1) + f t)) z =
        s * ((fwdDiff (2:ℚ[X]))^[k] f (z+1) + (fwdDiff (2:ℚ[X]))^[k] f z) := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply', fwdDiff]
      rw [ih (z+2), ih z]
      rw [show z+2+1=z+1+2 by ring]
      ring
  let scale : ℕ → ℕ → ℚ := Nat.rec (fun _ => 1)
    (fun k prev m => ((2*(k+1)+m:ℕ):ℚ)*prev (m+1))
  have scaleZ (m : ℕ) : scale 0 m = 1 := rfl
  have scaleS (k m : ℕ) : scale (k+1) m = ((2*(k+1)+m:ℕ):ℚ)*scale k (m+1) := rfl
  have scale_pos (k m : ℕ) : 0 < scale k m := by
    induction k generalizing m with
    | zero => simp [scaleZ, scaleS]
    | succ k ih =>
      change 0 < ((2*(k+1)+m : ℕ) : ℚ) * scale k (m+1)
      exact mul_pos (by positivity) (ih _)
  have falling_factor (k m : ℕ) (z : ℚ[X]) :
      (fwdDiff (2:ℚ[X]))^[k] (falling (2*k+m)) z =
        C (scale k m) * falling m z * mix k (z-(m:ℚ[X])) (z+1) := by
    induction k generalizing m z with
    | zero => simp [scaleZ, scaleS, mixZ, mixS]
    | succ k ih =>
      have hn : 2*(k+1)+m = (2*k+(m+1))+1 := by omega
      rw [hn, Function.iterate_succ_apply, falling_two_diff, iter_shift_sum, ih, ih]
      rw [falling_shift, falling_succ, mixS]
      have ha : z+1 - ((m+1 : ℕ) : ℚ[X]) = z-(m:ℚ[X]) := by push_cast; ring
      have hb : z - ((m+1 : ℕ) : ℚ[X]) = z-(m:ℚ[X])-1 := by push_cast; ring
      rw [ha,hb]
      simp only [scaleZ, scaleS, map_mul, map_natCast]
      push_cast
      ring
  let NonnegCoeffs (f : ℚ[X]) : Prop := ∀ i, 0 ≤ f.coeff i
  have nc_C {v : ℚ} (hv : 0 ≤ v) : NonnegCoeffs (C v) := by
    intro i
    rw [coeff_C]
    split <;> positivity
  have nc_X : NonnegCoeffs (X : ℚ[X]) := by
    intro i
    rw [coeff_X]
    split <;> positivity
  have nc_add {f g : ℚ[X]} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
      NonnegCoeffs (f+g) := by
    intro i
    rw [coeff_add]
    exact add_nonneg (hf _) (hg _)
  have nc_mul {f g : ℚ[X]} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
      NonnegCoeffs (f*g) := by
    intro i
    rw [coeff_mul]
    exact sum_nonneg (fun p _ => mul_nonneg (hf _) (hg _))
  have one_term {f g : ℚ[X]} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) (i j : ℕ) :
      f.coeff i * g.coeff j ≤ (f*g).coeff (i+j) := by
    rw [coeff_mul]
    exact single_le_sum (f := fun p : ℕ × ℕ => f.coeff p.1 * g.coeff p.2)
      (fun p _ => mul_nonneg (hf _) (hg _)) (a := (i,j)) (mem_antidiagonal.mpr rfl)
  let boundaryMix (k h : ℕ) := mix k (X-1) (X+C (h:ℚ)+1)
  have bm_step (k h : ℕ) :
      boundaryMix (k+2) h = (X+X+C (h:ℚ)) * boundaryMix (k+1) h +
        C ((k+1 : ℚ)*(h+2+k)) * boundaryMix k h := by
    unfold boundaryMix
    rw [mix_recurrence]
    simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
    push_cast
    ring
  have bm_pos (k h : ℕ) (hh : 0 < h) :
      NonnegCoeffs (boundaryMix k h) ∧ 0 < (boundaryMix k h).coeff 0 := by
    have hs : 0 < (h : ℚ) := by exact_mod_cast hh
    have hn : NonnegCoeffs (X+X+C (h:ℚ)) := nc_add (nc_add nc_X nc_X) (nc_C hs.le)
    induction k using Nat.twoStepInduction with
    | zero =>
      change NonnegCoeffs 1 ∧ 0 < (1:ℚ[X]).coeff 0
      exact ⟨by simpa using (nc_C (show 0 ≤ (1:ℚ) by norm_num)), by simp⟩
    | one =>
      have h₁ : boundaryMix 1 h = X+X+C (h:ℚ) := by
        unfold boundaryMix; rw [mix_one]; ring
      rw [h₁]
      exact ⟨hn, by simpa using hs⟩
    | more k hk hk₁ =>
      rw [bm_step]
      have hv : 0 ≤ (k+1:ℚ)*(h+2+k) := by positivity
      refine ⟨nc_add (nc_mul hn hk₁.1) (nc_mul (nc_C hv) hk.1), ?_⟩
      rw [coeff_add, mul_coeff_zero, coeff_C_mul]
      apply add_pos_of_pos_of_nonneg _ (mul_nonneg hv (hk.1 _))
      exact mul_pos (by simpa using hs) hk₁.2
  let boundaryFall (h : ℕ) : ℚ[X] := falling (h+1) (X+C (h:ℚ))
  have bf_step (h : ℕ) :
      boundaryFall (h+1) = (X+C ((h:ℚ)+1)) * boundaryFall h := by
    unfold boundaryFall
    simp only [Nat.cast_succ, map_add, map_one]
    rw [← add_assoc, falling_shift]
  have bf_nc (h : ℕ) : NonnegCoeffs (boundaryFall h) := by
    induction h with
    | zero => simpa [boundaryFall, falling] using nc_X
    | succ h ih =>
      rw [bf_step]
      exact nc_mul (nc_add nc_X (nc_C (by positivity))) ih
  have bf_pos (h d : ℕ) (hd : 0 < d) (hh : d ≤ h+1) :
      0 < (boundaryFall h).coeff d := by
    induction h generalizing d with
    | zero =>
      have : d = 1 := by omega
      subst d
      simp [boundaryFall, falling]
    | succ h ih =>
      rw [bf_step, add_mul, coeff_add, coeff_C_mul]
      by_cases hu : d ≤ h+1
      · apply add_pos_of_nonneg_of_pos ((nc_mul nc_X (bf_nc h)) _) (mul_pos (by positivity) (ih _ hd hu))
      · have he : d = (h+1)+1 := by omega
        rw [he, coeff_X_mul]
        exact add_pos_of_pos_of_nonneg (ih _ (by omega) (by omega)) (mul_nonneg (by positivity) (bf_nc h _))
  have transfer_coeff (k D : ℕ) (F : ℚ[X] → ℚ[X]) (x : ℚ) :
      (fwdDiff (2:ℚ))^[k] (fun z => (F (C z+X)).coeff D) x =
        ((fwdDiff (2:ℚ[X]))^[k] F (C x+X)).coeff D := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', fwdDiff, coeff_sub]
      rw [ih, ih]
      have he : C (x+2) + X = C x + X + (2:ℚ[X]) := by
        simp only [map_add, map_ofNat]; ring
      rw [he]
  have compose_falling (n : ℕ) (z : ℚ[X]) :
      (∏ i ∈ range n, (X - C (i:ℚ))).comp z = falling n z := by
    induction n with
    | zero => simp [falling]
    | succ n ih =>
      rw [prod_range_succ, mul_comp, ih, sub_comp, X_comp, C_comp, falling_succ]
      simp [mul_comm]
  have coefficient_factor (k D m : ℕ) :
      (k.factorial : ℚ) *
          (c (2*k+m) (2*((k:ℤ)+D)-(2*k+m:ℕ)) k : ℚ) =
        (C (scale k m) * falling m (C (2*(D:ℚ))+X) *
          mix k (C (2*(D:ℚ))+X-(m:ℚ[X])) (C (2*(D:ℚ))+X+1)).coeff D := by
    rw [A290268Kernel.falling_difference_identity]
    simp only [compose_falling, transfer_coeff, falling_factor]
  have boundary_coeff_pos (k D : ℕ) (hd : 0 < D) :
      0 < c (2*k+(2*D+1)) (-1) k := by
    have he := coefficient_factor k D (2*D+1)
    have hi : 2*((k:ℤ)+D) - ((2*k+(2*D+1):ℕ):ℤ) = -1 := by push_cast; ring
    rw [hi] at he
    have h₁ : C (2*(D:ℚ)) + X = X+C ((2*D:ℕ):ℚ) := by push_cast; ring
    have h₂ : C (2*(D:ℚ))+X-((2*D+1:ℕ):ℚ[X]) = X-1 := by
      simp only [map_mul, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]; ring
    rw [h₂, h₁] at he
    change _ = (C (scale k (2*D+1)) * boundaryFall (2*D) * boundaryMix k (2*D)).coeff D at he
    rw [mul_assoc, coeff_C_mul] at he
    obtain ⟨hg,hg₀⟩ := bm_pos k (2*D) (by omega)
    have hf := bf_pos (2*D) D hd (by omega)
    have hp := one_term (bf_nc (2*D)) hg D 0
    rw [Nat.add_zero] at hp
    have hpos := (mul_pos hf hg₀).trans_le hp
    have hm := (he ▸ mul_pos (scale_pos k (2*D+1)) hpos :
      0 < (k.factorial : ℚ) * (c (2*k+(2*D+1)) (-1) k : ℚ))
    exact_mod_cast pos_of_mul_pos_right hm (by positivity : 0 ≤ (k.factorial : ℚ))
  intro n k hn hk
  let D := (n-1)/2-k
  have hd : 0 < D := by dsimp [D]; omega
  have he : n = 2*k+(2*D+1) := by dsimp [D]; omega
  rw [he]
  exact boundary_coeff_pos k D hd
