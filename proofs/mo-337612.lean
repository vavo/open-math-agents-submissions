import OMAStatements.S_mo_337612
import Mathlib

open InnerProductGeometry

theorem OMA.solution : type_of% @OMA.S_mo_337612.main := by
  intro L hL hπ γ v _ hd ha
  rcases hπ.eq_or_lt with rfl | hπ
  · rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi, mul_zero]
    exact dist_nonneg
  let m := L / 2
  have hm : m ∈ Set.Icc 0 L := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hv := (hd m hm).2
  have hv₀ : v m ≠ 0 := by
    intro e
    simp [e] at hv
  let f t := inner ℝ (γ t) (v m) - Real.sin (t - m)
  have hf (t) (ht : t ∈ Set.Icc 0 L) :
      HasDerivWithinAt f (inner ℝ (v t) (v m) - Real.cos (t - m)) (Set.Icc 0 L) t := by
    have hi : HasDerivWithinAt (fun x => inner ℝ (γ x) (v m))
        (inner ℝ (v t) (v m)) (Set.Icc 0 L) t := by
      simpa using (hd t ht).1.inner ℝ (hasDerivWithinAt_const t (Set.Icc 0 L) (v m))
    convert! hi.sub (((hasDerivWithinAt_id t (Set.Icc 0 L)).sub_const m).sin) using 1; simp
  have lower (t) (ht : t ∈ Set.Icc 0 L) : Real.cos (t - m) ≤ inner ℝ (v t) (v m) := by
    rcases ht with ⟨ht₀, htL⟩
    have hb : angle (v t) (v m) ≤ |t - m| := by
      rcases lt_trichotomy t m with h | rfl | h
      · rw [abs_of_neg (sub_neg.mpr h), neg_sub]
        exact ha t ⟨ht₀, htL⟩ m hm h (by dsimp [m]; linarith)
      · simp [angle_self hv₀]
      · rw [abs_of_pos (sub_pos.mpr h), angle_comm]
        exact ha m hm t ⟨ht₀, htL⟩ h (by dsimp [m]; linarith)
    have hc := Real.antitoneOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨abs_nonneg _, abs_le.mpr ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩⟩ hb
    simpa [Real.cos_abs, cos_angle, (hd t ⟨ht₀, htL⟩).2, hv] using hc
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    (fun t ht => sub_nonneg.mpr (lower t (interior_subset ht)))
  have h := mono ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  change inner ℝ (γ 0) (v m) - Real.sin (0 - m) ≤
    inner ℝ (γ L) (v m) - Real.sin (L - m) at h
  rw [zero_sub, Real.sin_neg, show L - m = m by dsimp [m]; ring] at h
  have cs := real_inner_le_norm (γ L - γ 0) (v m)
  rw [hv, mul_one, ← dist_eq_norm, inner_sub_left] at cs
  change 2 * Real.sin m ≤ _
  linarith
