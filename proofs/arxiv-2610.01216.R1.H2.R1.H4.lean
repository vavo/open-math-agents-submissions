import OMAReductions.R_arxiv_2610_01216_R1_H2_R1

-- Large-order construction from @mrcoven94, proofs/arxiv-2610.01216.R1.H2.lean (#231386).
-- Adapts @apullin's NeonMorley and MorleyCert from proofs/arxiv-2610.01216.R1.H1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8558497d2b38e06aa2bb677315152456cd50dd7a/proofs/arxiv-2610.01216.R1.H1.lean (via LTS Wiki)


open Matrix BigOperators OMA.S_arxiv_2610_01216
open scoped NNReal

namespace MorleySmall

noncomputable def projection (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)

theorem projection_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    projection ι i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [projection, Matrix.one_apply]

theorem projection_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    (projection ι *ᵥ u) i = u i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j := by
  rw [projection, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem projection_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    projection ι *ᵥ (1 : ι → ℝ) = 0 := by
  ext i
  rw [projection_mulVec]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, hc]

theorem projection_rank {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (projection ι).rank = Fintype.card ι - 1 := by
  have he : (projection ι).mulVecLin.ker = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i, ?_⟩
      ext i
      have hh := congrFun hx i
      rw [projection_mulVec] at hh
      simpa using (sub_eq_zero.mp hh).symm
    · rintro ⟨a, rfl⟩
      rw [Matrix.mulVec_smul, projection_one, smul_zero]
  have h := (projection ι).mulVecLin.finrank_range_add_finrank_ker
  rw [he, finrank_span_singleton one_ne_zero, Module.finrank_fintype_fun_eq_card] at h
  change (projection ι).rank + 1 = Fintype.card ι at h
  omega

theorem projection_psd {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (projection ι).PosSemidef := by
  let J : Matrix ι ι ℝ := Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)
  have hJ : J*J=J := by
    ext i j
    rw [Matrix.mul_apply]
    simp [J, nsmul_eq_mul, show (Fintype.card ι : ℝ) ≠ 0 by positivity]
  have hid : projection ι * projection ι = projection ι := by
    change (1-J)*(1-J)=1-J
    simp [sub_mul, mul_sub, hJ]
  have hs : (projection ι).conjTranspose = projection ι := by
    ext i j
    simp [Matrix.conjTranspose_apply, projection_entry, eq_comm]
  simpa only [hs, hid] using Matrix.posSemidef_conjTranspose_mul_self (projection ι)

theorem gram_rank {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℝ} (hu : IsUnit U) {l : ℝ} (hl : 0 < l) :
    let H := l • (U.conjTranspose * projection ι * U)
    H.PosSemidef ∧ H.rank = Fintype.card ι - 1 := by
  dsimp only
  have hdet : U.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hdett : U.conjTranspose.det ≠ 0 := by simpa [Matrix.det_conjTranspose] using hdet
  refine ⟨((projection_psd (ι := ι)).conjTranspose_mul_mul_same U).smul hl.le, ?_⟩
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hl.ne'),
    Matrix.rank_mul_eq_left_of_det_ne_zero U _ hdet,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdett, projection_rank]

end MorleySmall

namespace NeonMorley

/-! ### Part 1: Shared Matrix Criterion and Circulant Fourier Bridge -/

noncomputable def phi (z : ℝ) : ℝ := (3 * z - z ^ 3) / 2

lemma phi_taylor (a x : ℝ) :
    phi (a + x) = phi a + ((3 - 3 * a ^ 2) / 2) * x + (-3 * a / 2) * x ^ 2 + (-1 / 2) * x ^ 3 := by
  unfold phi; ring

lemma one_sub_phi (y : ℝ) :
    1 - phi y = (1 - y) ^ 2 * (y + 2) / 2 := by
  unfold phi; ring

/-- The centering projection P = I - (1/(n+1)) J on Fin (n+1). -/
noncomputable def centerProj (n : ℕ) : ShapeMatrix n :=
  fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (n + 1 : ℝ)

lemma centeredWeight_eq_diag_mul_proj {n : ℕ} (d : Fin (n + 1) → ℝ) :
    centeredWeight d = diagonal d * centerProj n * diagonal d := by
  ext i j
  simp [centeredWeight, centerProj, Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; ring
  · ring

lemma centerProj_mulVec_one (n : ℕ) :
    (centerProj n).mulVec (fun _ => 1) = 0 := by
  ext i
  have hm : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Matrix.mulVec, dotProduct, centerProj, Pi.zero_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [hm]
  ring

lemma centerProj_eq (n : ℕ) :
    centerProj n = MorleySmall.projection (Fin (n + 1)) := by
  ext i j
  rw [MorleySmall.projection_entry]
  simp [centerProj, one_div]

lemma gram_psd_rank {n : ℕ} {K H : ShapeMatrix n} {d : Fin (n + 1) → ℝ}
    (hsym : ∀ i j, K i j = K j i) (hd : ∀ i, 0 < d i)
    (hinj : ∀ v : Fin (n + 1) → ℝ, K.mulVec v = 0 → v = 0)
    (hH : H = (4 : ℝ) • (K * centeredWeight d * K)) :
    H.PosSemidef ∧ H.rank = n := by
  have hK : IsUnit K := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro he
    obtain ⟨v, hv, hvK⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    exact hv (hinj _ hvK)
  have hd' : IsUnit (diagonal d) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => isUnit_iff_ne_zero.mpr (hd i).ne'
  have hKC : K.conjTranspose = K := by ext i j; exact hsym j i
  have hdc : (diagonal d).conjTranspose = diagonal d := by simp
  have hEq : H = (4 : ℝ) • ((diagonal d * K).conjTranspose *
      MorleySmall.projection (Fin (n+1)) * (diagonal d * K)) := by
    rw [hH, centeredWeight_eq_diag_mul_proj, centerProj_eq, Matrix.conjTranspose_mul, hKC, hdc]
    simp only [Matrix.mul_assoc]
  obtain ⟨hp, hr⟩ := MorleySmall.gram_rank (hd'.mul hK) (by norm_num : (0 : ℝ) < 4)
  rw [hEq]
  exact ⟨hp, by simpa using hr⟩

lemma gram_mulVec_one_eq_zero {n : ℕ} {K H : ShapeMatrix n} {c d0 : ℝ}
    (hK1 : K.mulVec (fun _ => 1) = fun _ => c)
    (hH : H = (4 : ℝ) • (K * centeredWeight (fun _ => d0) * K)) :
    H.mulVec (fun _ => 1) = 0 := by
  rw [hH, centeredWeight_eq_diag_mul_proj, Matrix.smul_mulVec]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hK1]
  have h1 : (diagonal (fun _ : Fin (n + 1) => d0)).mulVec (fun _ => c) =
      (d0 * c) • (fun _ => 1) := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [h1, Matrix.mulVec_smul, centerProj_mulVec_one, smul_zero,
    Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

def conv {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  ∑ r : ZMod m, u r * v (k - r)

lemma conv_even {m : ℕ} [NeZero m] {u v : ZMod m → ℝ}
    (hu : ∀ k, u (-k) = u k) (hv : ∀ k, v (-k) = v k) :
    ∀ k, conv u v (-k) = conv u v k := by
  intro k
  unfold conv
  rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [Equiv.neg_apply, hu r]
  have hsub : -k - -r = -(k - r) := by ring
  rw [hsub, hv (k - r)]

noncomputable def zmodChar (m : ℕ) (k j : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (m : ℂ))

lemma zmodChar_eq_exp_mul (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m k j = Complex.exp (2 * Real.pi * Complex.I * ((k * j).val : ℂ) / (m : ℂ)) := by
  unfold zmodChar
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [ZMod.val_mul]
  have hdiv : (k.val * j.val : ℕ) = (k.val * j.val) % m + m * ((k.val * j.val) / m) :=
    (Nat.mod_add_div _ _).symm
  conv_lhs => rw [hdiv]
  push_cast
  have hsplit : 2 * ↑Real.pi * Complex.I * (↑(k.val * j.val % m) + ↑m * ↑(k.val * j.val / m)) / ↑m =
      2 * ↑Real.pi * Complex.I * ↑(k.val * j.val % m) / ↑m +
      ↑(k.val * j.val / m) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hm]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma zmodChar_zero_left (m : ℕ) (j : ZMod m) : zmodChar m 0 j = 1 := by
  simp [zmodChar]

lemma zmodChar_zero_right (m : ℕ) (k : ZMod m) : zmodChar m k 0 = 1 := by
  simp [zmodChar]

lemma zmodChar_add_left (m : ℕ) [NeZero m] (k₁ k₂ j : ZMod m) :
    zmodChar m (k₁ + k₂) j = zmodChar m k₁ j * zmodChar m k₂ j := by
  rw [zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, ← Complex.exp_add]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmul : (k₁ + k₂) * j = k₁ * j + k₂ * j := add_mul k₁ k₂ j
  rw [hmul, ZMod.val_add]
  have hdiv : (k₁ * j).val + (k₂ * j).val =
      ((k₁ * j).val + (k₂ * j).val) % m + m * (((k₁ * j).val + (k₂ * j).val) / m) :=
    (Nat.mod_add_div _ _).symm
  have hdivC : ((k₁ * j).val : ℂ) + ((k₂ * j).val : ℂ) =
      ↑(((k₁ * j).val + (k₂ * j).val) % m) + ↑m * ↑(((k₁ * j).val + (k₂ * j).val) / m) := by
    exact_mod_cast hdiv
  have hsplit : 2 * ↑Real.pi * Complex.I * ↑(k₁ * j).val / ↑m +
      2 * ↑Real.pi * Complex.I * ↑(k₂ * j).val / ↑m =
      2 * ↑Real.pi * Complex.I * ↑(((k₁ * j).val + (k₂ * j).val) % m) / ↑m +
      ↑(((k₁ * j).val + (k₂ * j).val) / m) * (2 * ↑Real.pi * Complex.I) := by
    rw [← add_div, ← mul_add, hdivC]
    field_simp [hm]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma zmodChar_add_right (m : ℕ) [NeZero m] (k j₁ j₂ : ZMod m) :
    zmodChar m k (j₁ + j₂) = zmodChar m k j₁ * zmodChar m k j₂ := by
  have hcomm : ∀ a b : ZMod m, zmodChar m a b = zmodChar m b a := by
    intro a b; simp [zmodChar, mul_comm]
  rw [hcomm k (j₁ + j₂), zmodChar_add_left, hcomm j₁ k, hcomm j₂ k]

lemma zmodChar_neg_left (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m (-k) j = (zmodChar m k j)⁻¹ := by
  have h := zmodChar_add_left m (-k) k j
  rw [neg_add_cancel, zmodChar_zero_left] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma zmodChar_neg_right (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m k (-j) = (zmodChar m k j)⁻¹ := by
  have h := zmodChar_add_right m k (-j) j
  rw [neg_add_cancel, zmodChar_zero_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma zmodChar_sub_right (m : ℕ) [NeZero m] (k j₁ j₂ : ZMod m) :
    zmodChar m k (j₁ - j₂) = zmodChar m k j₁ * (zmodChar m k j₂)⁻¹ := by
  rw [sub_eq_add_neg, zmodChar_add_right, zmodChar_neg_right]

lemma zmodChar_norm (m : ℕ) (k j : ZMod m) : ‖zmodChar m k j‖ = 1 := by
  unfold zmodChar
  have h : 2 * ↑Real.pi * Complex.I * ↑(k.val * j.val) / ↑m =
      ↑(2 * Real.pi * ((k.val * j.val : ℕ) : ℝ) / (m : ℝ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma zmodChar_conj (m : ℕ) [NeZero m] (k j : ZMod m) :
    starRingEnd ℂ (zmodChar m k j) = zmodChar m (-k) j := by
  rw [zmodChar_neg_left]
  have hnorm : ‖zmodChar m k j‖ = 1 := zmodChar_norm m k j
  have hmul : zmodChar m k j * starRingEnd ℂ (zmodChar m k j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma char_one_ne {m : ℕ} [NeZero m] [Fact (1 < m)] {k : ZMod m} (hk : k ≠ 0) :
    zmodChar m k 1 ≠ 1 := by
  unfold zmodChar
  rw [ZMod.val_one, mul_one]
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨t, ht⟩ := h1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((k.val : ℕ) : ℂ) = (t : ℂ) * (m : ℂ) := by
    have h' : 2 * ↑Real.pi * Complex.I * ↑k.val = ↑t * (2 * ↑Real.pi * Complex.I) * ↑m := by
      have := congrArg (· * (m : ℂ)) ht
      simpa [div_mul_cancel₀ _ hm] using this
    have h'' : 2 * ↑Real.pi * Complex.I * ↑k.val = 2 * ↑Real.pi * Complex.I * (↑t * ↑m) := by
      linear_combination h'
    exact mul_left_cancel₀ h2piI h''
  have hZ : (k.val : ℤ) = t * (m : ℤ) := by exact_mod_cast hmul
  have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun hv => hk (by rw [← ZMod.natCast_zmod_val k, hv]; simp))
  have hlt : k.val < m := ZMod.val_lt k
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht_pos : 0 < t := by nlinarith
  nlinarith

lemma sum_zmodChar_eq (m : ℕ) [NeZero m] (k : ZMod m) :
    ∑ j : ZMod m, zmodChar m k j = if k = 0 then (m : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [zmodChar_zero_left]
  · have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by
        have := NeZero.ne m; omega
      subst hm1
      exact hk (Subsingleton.elim k 0)
    have : Fact (1 < m) := ⟨hm_gt1⟩
    have hne := char_one_ne hk
    have hshift : (∑ j : ZMod m, zmodChar m k j) * zmodChar m k 1 =
        ∑ j : ZMod m, zmodChar m k j := by
      rw [Finset.sum_mul]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [zmodChar_add_right]
    have hzero : (∑ j : ZMod m, zmodChar m k j) * (zmodChar m k 1 - 1) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)

/-- Real inverse Fourier transform of an even function u : ZMod m → ℝ. -/
noncomputable def idftReal {m : ℕ} [NeZero m] (u : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  (∑ k : ZMod m, (u k : ℂ) * zmodChar m k j).re

lemma idft_ofReal {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (j : ZMod m) :
    ((idftReal u j : ℝ) : ℂ) = ∑ k : ZMod m, (u k : ℂ) * zmodChar m k j := by
  let S : ℂ := ∑ k : ZMod m, (u k : ℂ) * zmodChar m k j
  have hconj : starRingEnd ℂ S = S := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, zmodChar_conj]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [hu k]
  have him : S.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  unfold idftReal
  change (S.re : ℂ) = S
  apply Complex.ext
  · simp
  · simp [him]

lemma idftReal_even {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (j : ZMod m) :
    idftReal u (-j) = idftReal u j := by
  have h1 : ((idftReal u (-j) : ℝ) : ℂ) = ((idftReal u j : ℝ) : ℂ) := by
    rw [idft_ofReal hu (-j), idft_ofReal hu j]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Equiv.neg_apply, hu k, zmodChar_neg_left, zmodChar_neg_right, inv_inv]
  exact_mod_cast h1

lemma idftReal_zero {m : ℕ} [NeZero m] (u : ZMod m → ℝ) :
    idftReal u 0 = ∑ k : ZMod m, u k := by
  unfold idftReal
  simp [zmodChar_zero_right]

lemma abs_idftReal_le {m : ℕ} [NeZero m] (u : ZMod m → ℝ) (j : ZMod m) :
    |idftReal u j| ≤ ∑ k : ZMod m, |u k| := by
  unfold idftReal
  calc |(∑ k : ZMod m, (u k : ℂ) * zmodChar m k j).re|
      ≤ ‖∑ k : ZMod m, (u k : ℂ) * zmodChar m k j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k : ZMod m, ‖(u k : ℂ) * zmodChar m k j‖ := norm_sum_le _ _
    _ = ∑ k : ZMod m, |u k| := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, zmodChar_norm, mul_one]

lemma idftReal_mul {m : ℕ} [NeZero m] {u v : ZMod m → ℝ}
    (hu : ∀ k, u (-k) = u k) (hv : ∀ k, v (-k) = v k) (j : ZMod m) :
    idftReal u j * idftReal v j = idftReal (conv u v) j := by
  have h : (((idftReal u j * idftReal v j : ℝ) : ℂ)) = ((idftReal (conv u v) j : ℝ) : ℂ) := by
    push_cast
    rw [idft_ofReal hu, idft_ofReal hv, idft_ofReal (conv_even hu hv)]
    rw [Finset.sum_mul_sum]
    simp only [conv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft r)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [Equiv.coe_addLeft, add_sub_cancel_left, zmodChar_add_left]
    ring
  exact_mod_cast h

lemma dft_idftReal {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (k : ZMod m) :
    ∑ j : ZMod m, (idftReal u j : ℂ) * zmodChar m (-k) j = (m : ℂ) * (u k : ℂ) := by
  simp_rw [idft_ofReal hu, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ r : ZMod m, ∑ j : ZMod m, (u r : ℂ) * zmodChar m r j * zmodChar m (-k) j
      = ∑ r : ZMod m, (u r : ℂ) * ∑ j : ZMod m, zmodChar m (r - k) j := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [sub_eq_add_neg, zmodChar_add_left]
        ring
    _ = ∑ r : ZMod m, (u r : ℂ) * (if r - k = 0 then (m : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun r _ => by rw [sum_zmodChar_eq])
    _ = (m : ℂ) * (u k : ℂ) := by
        have h : ∀ r : ZMod m, (r - k = 0) ↔ (r = k) := fun r => sub_eq_zero
        simp [h, mul_comm]

/-- A reflected pair would force the same Fourier coefficient at frequency 1
and at one of frequencies 2 and 3. -/
lemma circulant_noReflection {m : ℕ} [NeZero m]
    (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k)
    (h12 : u 1 ≠ u 2) (h13 : u 1 ≠ u 3) :
    let c : ZMod m → ℝ := fun r => if r = 0 then 1 else a + idftReal u r / (m : ℝ)
    ∀ i j : ZMod m, i ≠ j → ∃ k : ZMod m, k ≠ i ∧ k ≠ j ∧ c (k-i) ≠ c (k-j) := by
  classical
  intro c i j hij
  by_contra! h
  let s := j-i
  have hs : s ≠ 0 := sub_ne_zero.mpr hij.symm
  let w := idftReal u
  let v : ZMod m → ℝ := fun r => if r = 0 then w s else w r
  have period (r : ZMod m) : v (r-s) = v r := by
    by_cases h0 : r = 0
    · subst r
      simpa [v, hs, w] using idftReal_even hu s
    by_cases hrs : r = s
    · subst r
      simp [v]
    have hk := h (r+i) (by simpa using h0)
      (show r+i ≠ j from fun he => hrs (by dsimp [s]; rw [← he]; simp))
    rw [add_sub_cancel_right, show r+i-j = r-s by dsimp [s]; abel] at hk
    have hh : w r / (m : ℝ) = w (r-s) / (m : ℝ) := by
      simpa [c, w, h0, sub_ne_zero.mpr hrs] using hk
    have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hh' := congrArg (· * (m : ℝ)) hh
    simpa [v, h0, sub_ne_zero.mpr hrs, div_mul_cancel₀ _ hmr] using hh'.symm
  have val_eq (k : ZMod m) (hk : k*s ≠ 0) :
      (m : ℂ) * (u k : ℂ) = ((w 0 - w s : ℝ) : ℂ) := by
    let A : ℂ := ∑ r : ZMod m, (v r : ℂ) * zmodChar m (-k) r
    have hshift : A = A * zmodChar m (-k) s := by
      unfold A
      rw [Finset.sum_mul]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight s)]
      apply Finset.sum_congr rfl
      intro r _
      change (v (r+s) : ℂ) * zmodChar m (-k) (r+s) =
        (v r : ℂ) * zmodChar m (-k) r * zmodChar m (-k) s
      have hv := period (r+s)
      rw [add_sub_cancel_right] at hv
      rw [← hv, zmodChar_add_right]
      ring
    have hne : zmodChar m (-k) s ≠ 1 := by
      have hks : (-k)*s ≠ 0 := by simpa [neg_mul] using hk
      have hm : 1 < m := by
        by_contra! hm
        have hm0 := NeZero.ne m
        have hm1 : m = 1 := by omega
        subst m
        exact hks (Subsingleton.elim _ _)
      have : Fact (1 < m) := ⟨hm⟩
      have he : zmodChar m (-k) s = zmodChar m ((-k)*s) 1 := by
        rw [zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, mul_one]
      rw [he]
      exact char_one_ne hks
    have hAz : A = 0 := by
      have hz : A * (1-zmodChar m (-k) s) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne.symm)
    have hterm (r : ZMod m) : (w r : ℂ) * zmodChar m (-k) r =
        (v r : ℂ) * zmodChar m (-k) r + if r = 0 then ((w 0-w s : ℝ) : ℂ) else 0 := by
      by_cases hr : r = 0
      · subst r
        simp [v, zmodChar_zero_right]
      · simp [v, hr]
    rw [← dft_idftReal hu]
    change (∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r) = _
    simp_rw [hterm, Finset.sum_add_distrib]
    change A + _ = _
    simp [hAz]
  have eq_one (k : ZMod m) (hk : k*s ≠ 0) : u 1 = u k := by
    have h1 := val_eq 1 (by simpa using hs)
    have h := val_eq k hk
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    exact_mod_cast mul_left_cancel₀ hm (h1.trans h.symm)
  by_cases h2 : (2 : ZMod m)*s = 0
  · apply h13 (eq_one 3 ?_)
    rw [show (3 : ZMod m) = 2+1 by ring, add_mul, h2, one_mul, zero_add]
    exact hs
  · exact h12 (eq_one 2 h2)

/-- Main Fourier Bridge Theorem: any even solution of the fixed-point equations on ZMod m
    with the four elementary side inequalities yields a Morley simplex with no reflections. -/
theorem circulant_of_fixedPt {n : ℕ} 
    (a : ℝ) (u : ZMod (n + 1) → ℝ)
    (heven : ∀ k, u (-k) = u k)
    (hfp0 : 1 + ((n + 1 : ℕ) : ℝ) * phi a - phi (a + (∑ k, u k) / (n + 1 : ℝ)) +
      ((3 - 3 * a ^ 2) / 2) * u 0 +
      ((-3 * a / 2) / (n + 1 : ℝ)) * conv u u 0 +
      ((-1 / 2) / ((n + 1 : ℝ) ^ 2)) * conv (conv u u) u 0 = 0)
    (hfp_ne : ∀ k : ZMod (n + 1), k ≠ 0 →
      ((3 - 3 * a ^ 2) / 2) * u k +
      ((-3 * a / 2) / (n + 1 : ℝ)) * conv u u k +
      ((-1 / 2) / ((n + 1 : ℝ) ^ 2)) * conv (conv u u) u k =
      ((a + (∑ r, u r) / (n + 1 : ℝ) + 2) / 2) *
        (2 * (1 - (a + (∑ r, u r) / (n + 1 : ℝ))) * u k + (u k) ^ 2))
    (hs_pos : 0 < (a + (∑ r, u r) / (n + 1 : ℝ) + 2) / 2)
    (hK_lo : 1 < a - (∑ k, |u k|) / (n + 1 : ℝ))
    (hK_hi : a + (∑ k, |u k|) / (n + 1 : ℝ) < 2)
    (hlam0_pos : 0 < 1 + (n : ℝ) * a + u 0 - (∑ r, u r) / (n + 1 : ℝ))
    (hlam_neg : ∀ k : ZMod (n + 1), k ≠ 0 → 1 - (a + (∑ r, u r) / (n + 1 : ℝ)) + u k < 0)
    (hneq : u 1 ≠ u 2) (hneq' : u 1 ≠ u 3) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  let m : ℕ := n + 1
  have : NeZero m := ⟨Nat.succ_ne_zero n⟩
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let w : ZMod m → ℝ := idftReal u
  let c : ZMod m → ℝ := fun r => if r = 0 then 1 else a + w r / (m : ℝ)
  let e : Fin (n + 1) ≃ ZMod m := (ZMod.finEquiv m).toEquiv
  let K : ShapeMatrix n := fun i j => c (e i - e j)
  let H : ShapeMatrix n := normalGram K
  let w0 : ℝ := ∑ r : ZMod m, u r
  let y : ℝ := a + w0 / (m : ℝ)
  let s : ℝ := (y + 2) / 2
  have hs_pos' : 0 < s := by
    dsimp only [s, y, w0, m]; push_cast; exact hs_pos
  let d0 : ℝ := Real.sqrt s / 2
  have hd0_pos : 0 < d0 := by dsimp only [d0]; positivity
  have h4d0 : 4 * d0 ^ 2 = s := by
    dsimp only [d0]
    rw [div_pow, Real.sq_sqrt hs_pos'.le]
    ring
  have hc_even : ∀ r : ZMod m, c (-r) = c r := by
    intro r
    dsimp only [c]
    by_cases hr : r = 0
    · simp [hr]
    · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
      simp [hr, hnr, w, idftReal_even heven]
  have hK_sym : ∀ i j, K i j = K j i := by
    intro i j
    dsimp only [K]
    rw [← neg_sub, hc_even]
  have hK_diag : ∀ i, K i i = 1 := by
    intro i; simp [K, c]
  have hK_range : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2 := by
    intro i j hij
    have hne : e i - e j ≠ 0 := sub_ne_zero.mpr (fun h => hij (e.injective h))
    simp only [K, c, hne, ↓reduceIte]
    have habs : |w (e i - e j)| ≤ ∑ k : ZMod m, |u k| := abs_idftReal_le u _
    have hbd := abs_le.mp habs
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlo' : 1 < a - (∑ k, |u k|) / (m : ℝ) := by dsimp only [m]; push_cast; exact hK_lo
    have hhi' : a + (∑ k, |u k|) / (m : ℝ) < 2 := by dsimp only [m]; push_cast; exact hK_hi
    constructor
    · have : -((∑ k, |u k|) / (m : ℝ)) ≤ w (e i - e j) / (m : ℝ) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hbd.1 hm_pos.le
      linarith
    · have : w (e i - e j) / (m : ℝ) ≤ (∑ k, |u k|) / (m : ℝ) :=
        div_le_div_of_nonneg_right hbd.2 hm_pos.le
      linarith
  let lam : ZMod m → ℝ := fun k =>
    if k = 0 then 1 + (n : ℝ) * a + u 0 - w0 / (m : ℝ) else 1 - y + u k
  let mu : ZMod m → ℝ := fun k => if k = 0 then 0 else s * (lam k) ^ 2
  have hK_eig : ∀ k : ZMod m,
      ∑ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r = (lam k : ℂ) := by
    intro k
    have hsum_c : ∑ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r =
        (1 - a - w 0 / (m : ℝ) : ℂ) +
        (a : ℂ) * (∑ r : ZMod m, zmodChar m (-k) r) +
        (1 / (m : ℂ)) * (∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r) := by
      have hterm : ∀ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r =
          (if r = 0 then ((1 - a - w 0 / (m : ℝ) : ℝ) : ℂ) else 0) +
          (a : ℂ) * zmodChar m (-k) r +
          (1 / (m : ℂ)) * ((w r : ℂ) * zmodChar m (-k) r) := by
        intro r
        by_cases hr : r = 0
        · subst hr
          simp only [c, ↓reduceIte, zmodChar_zero_right, mul_one, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
          ring
        · simp only [c, hr, ↓reduceIte, zero_add, Complex.ofReal_add, Complex.ofReal_div,
            Complex.ofReal_natCast]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq']
    rw [hsum_c, sum_zmodChar_eq, dft_idftReal heven]
    have hdivm : (1 / (m : ℂ)) * ((m : ℂ) * (u k : ℂ)) = (u k : ℂ) := by
      field_simp [hmC]
    rw [hdivm]
    have hw0 : w 0 = w0 := idftReal_zero u
    rw [hw0]
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero, ↓reduceIte, lam]
      have hm_n : (m : ℂ) = (n : ℂ) + 1 := by simp [m]
      rw [hm_n]
      push_cast
      ring
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp only [hnk, hk, ↓reduceIte, lam, y]
      push_cast
      ring
  have hH_eig : ∀ k : ZMod m,
      ∑ r : ZMod m, (phi (c r) : ℂ) * zmodChar m (-k) r = (mu k : ℂ) := by
    intro k
    let p0 : ℝ := phi a
    let p1 : ℝ := (3 - 3 * a ^ 2) / 2
    let p2 : ℝ := -3 * a / 2
    let p3 : ℝ := -1 / 2
    have hw2 : ∀ r, (w r) ^ 2 = idftReal (conv u u) r := by
      intro r; rw [sq, idftReal_mul heven heven]
    have hw3 : ∀ r, (w r) ^ 3 = idftReal (conv (conv u u) u) r := by
      intro r
      rw [pow_succ, hw2, idftReal_mul (conv_even heven heven) heven]
    have hterm : ∀ r : ZMod m, (phi (c r) : ℂ) * zmodChar m (-k) r =
        (if r = 0 then ((1 - phi (a + w 0 / (m : ℝ)) : ℝ) : ℂ) else 0) +
        (p0 : ℂ) * zmodChar m (-k) r +
        (p1 / (m : ℂ)) * ((w r : ℂ) * zmodChar m (-k) r) +
        (p2 / ((m : ℂ) ^ 2)) * (((w r) ^ 2 : ℝ) * zmodChar m (-k) r) +
        (p3 / ((m : ℂ) ^ 3)) * (((w r) ^ 3 : ℝ) * zmodChar m (-k) r) := by
      intro r
      by_cases hr : r = 0
      · subst hr
        have hphi1 : phi 1 = 1 := by unfold phi; norm_num
        have htyC := congrArg ((↑) : ℝ → ℂ) (phi_taylor a (w 0 / (m : ℝ)))
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_natCast] at htyC
        simp only [c, ↓reduceIte, hphi1, zmodChar_zero_right, mul_one, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_pow]
        rw [htyC]
        dsimp only [p0, p1, p2, p3]
        push_cast
        ring
      · simp only [c, hr, ↓reduceIte, zero_add]
        have htyC := congrArg ((↑) : ℝ → ℂ) (phi_taylor a (w r / (m : ℝ)))
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_natCast] at htyC
        rw [htyC]
        dsimp only [p0, p1, p2, p3]
        push_cast
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_zmodChar_eq]
    have h1 : ∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r = (m : ℂ) * (u k : ℂ) :=
      dft_idftReal heven k
    have h2 : ∑ r : ZMod m, ((w r ^ 2 : ℝ) : ℂ) * zmodChar m (-k) r =
        (m : ℂ) * (conv u u k : ℂ) := by
      simp_rw [hw2]; exact dft_idftReal (conv_even heven heven) k
    have h3 : ∑ r : ZMod m, ((w r ^ 3 : ℝ) : ℂ) * zmodChar m (-k) r =
        (m : ℂ) * (conv (conv u u) u k : ℂ) := by
      simp_rw [hw3]
      exact dft_idftReal (conv_even (conv_even heven heven) heven) k
    rw [h1, h2, h3]
    have hw0 : w 0 = w0 := idftReal_zero u
    rw [hw0]
    have hsimp : (p1 : ℂ) / (m : ℂ) * ((m : ℂ) * (u k : ℂ)) +
        (p2 : ℂ) / (m : ℂ) ^ 2 * ((m : ℂ) * (conv u u k : ℂ)) +
        (p3 : ℂ) / (m : ℂ) ^ 3 * ((m : ℂ) * (conv (conv u u) u k : ℂ)) =
        (p1 : ℂ) * (u k : ℂ) + ((p2 : ℂ) / (m : ℂ)) * (conv u u k : ℂ) +
        ((p3 : ℂ) / (m : ℂ) ^ 2) * (conv (conv u u) u k : ℂ) := by
      field_simp [hmC]
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero, ↓reduceIte, mu]
      have hfp0R : 1 + (m : ℝ) * p0 - phi y + p1 * u 0 + (p2 / (m : ℝ)) * conv u u 0 +
          (p3 / (m : ℝ) ^ 2) * conv (conv u u) u 0 = 0 := by
        dsimp only [p0, p1, p2, p3, y, w0, m]; push_cast at hfp0 ⊢; exact hfp0
      have hfp0C := congrArg ((↑) : ℝ → ℂ) hfp0R
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] at hfp0C
      have hy_eq : a + w0 / (m : ℝ) = y := rfl
      rw [hy_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero]
      linear_combination hsimp + hfp0C
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp only [hnk, hk, ↓reduceIte, mu, lam]
      have hfpkR : p1 * u k + (p2 / (m : ℝ)) * conv u u k +
          (p3 / (m : ℝ) ^ 2) * conv (conv u u) u k = s * (2 * (1 - y) * u k + (u k) ^ 2) := by
        dsimp only [p1, p2, p3, s, y, w0, m]; push_cast; exact hfp_ne k hk
      have hfpkC := congrArg ((↑) : ℝ → ℂ) hfpkR
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] at hfpkC
      have h1subR : 1 - phi y = s * (1 - y) ^ 2 := by
        dsimp only [s]; linear_combination one_sub_phi y
      have h1subC := congrArg ((↑) : ℝ → ℂ) h1subR
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one] at h1subC
      have hy_eq : a + w0 / (m : ℝ) = y := rfl
      rw [hy_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_add]
      linear_combination h1subC + hsimp + hfpkC
  -- Prove H = 4 • (K * centeredWeight d * K) via Fourier expansion
  let d : Fin (n + 1) → ℝ := fun _ => d0
  have hK_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (K i j : ℂ) * zmodChar m k (e j) =
        (lam k : ℂ) * zmodChar m k (e i) := by
    intro k i
    rw [← Equiv.sum_comp e.symm]
    simp only [K, Equiv.apply_symm_apply]
    rw [← Equiv.sum_comp (Equiv.subLeft (e i))]
    have hterm : ∀ r : ZMod m, (c (e i - (e i - r)) : ℂ) * zmodChar m k (e i - r) =
        ((c r : ℂ) * zmodChar m (-k) r) * zmodChar m k (e i) := by
      intro r
      rw [sub_sub_cancel, zmodChar_sub_right, zmodChar_neg_left]
      ring
    simp_rw [Equiv.subLeft_apply, hterm, ← Finset.sum_mul, hK_eig]
  have hH_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (H i j : ℂ) * zmodChar m k (e j) =
        (mu k : ℂ) * zmodChar m k (e i) := by
    intro k i
    rw [← Equiv.sum_comp e.symm]
    simp only [H, normalGram, K, Equiv.apply_symm_apply]
    rw [← Equiv.sum_comp (Equiv.subLeft (e i))]
    have hterm : ∀ r : ZMod m, (phi (c (e i - (e i - r))) : ℂ) * zmodChar m k (e i - r) =
        ((phi (c r) : ℂ) * zmodChar m (-k) r) * zmodChar m k (e i) := by
      intro r
      rw [sub_sub_cancel, zmodChar_sub_right, zmodChar_neg_left]
      ring
    simp_rw [Equiv.subLeft_apply]
    have hphi_eq : ∀ r : ZMod m,
        ((3 * c (e i - (e i - r)) - c (e i - (e i - r)) ^ 3) / 2 : ℝ) =
        phi (c (e i - (e i - r))) := fun _ => rfl
    simp_rw [hphi_eq, hterm, ← Finset.sum_mul, hH_eig]
  have hP_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (centerProj n i j : ℂ) * zmodChar m k (e j) =
        (if k = 0 then (0 : ℂ) else 1) * zmodChar m k (e i) := by
    intro k i
    have hterm : ∀ j : Fin (n + 1), (centerProj n i j : ℂ) * zmodChar m k (e j) =
        (if i = j then zmodChar m k (e j) else 0) - (1 / (m : ℂ)) * zmodChar m k (e j) := by
      intro j
      dsimp only [centerProj, m]
      split_ifs with h <;> push_cast <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hsum : ∑ j : Fin (n + 1), zmodChar m k (e j) = if k = 0 then (m : ℂ) else 0 := by
      rw [← Equiv.sum_comp e.symm]
      simp only [Equiv.apply_symm_apply]
      exact sum_zmodChar_eq m k
    rw [hsum]
    split_ifs with hk
    · subst hk
      simp only [zmodChar_zero_left, zero_mul]
      field_simp [hmC]
      ring
    · simp
  have hRHS_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (((4 : ℝ) • (K * centeredWeight d * K)) i j : ℂ) * zmodChar m k (e j) =
        (mu k : ℂ) * zmodChar m k (e i) := by
    intro k i
    have hrew : (4 : ℝ) • (K * centeredWeight d * K) = s • (K * centerProj n * K) := by
      rw [centeredWeight_eq_diag_mul_proj]
      ext a' b'
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, d,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [← h4d0]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    rw [hrew]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    have hstep1 : ∑ j : Fin (n + 1), ∑ x : Fin (n + 1), ∑ y' : Fin (n + 1),
            (s : ℂ) * ((K i y' : ℂ) * (centerProj n y' x : ℂ) * (K x j : ℂ)) * zmodChar m k (e j) =
        (s : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
            ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) *
              ∑ j : Fin (n + 1), (K x j : ℂ) * zmodChar m k (e j) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hstep1]
    simp_rw [hK_char]
    have hstep2 : (s : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) * ((lam k : ℂ) * zmodChar m k (e x)) =
        (s : ℂ) * (lam k : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) * zmodChar m k (e x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hstep2]
    simp_rw [hP_char]
    have hstep3 : (s : ℂ) * (lam k : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ((if k = 0 then (0 : ℂ) else 1) * zmodChar m k (e y')) =
        (s : ℂ) * (lam k : ℂ) * (if k = 0 then (0 : ℂ) else 1) *
          ∑ y' : Fin (n + 1), (K i y' : ℂ) * zmodChar m k (e y') := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    rw [hstep3, hK_char]
    by_cases hk : k = 0
    · subst hk; simp [mu]
    · simp only [hk, ↓reduceIte, mu, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hgram : H = (4 : ℝ) • (K * centeredWeight d * K) := by
    ext i j
    have hC : (H i j : ℂ) = (((4 : ℝ) • (K * centeredWeight d * K)) i j : ℂ) := by
      have hinv : ∀ (A : ShapeMatrix n),
          (m : ℂ) * (A i j : ℂ) =
          ∑ k : ZMod m, (∑ l : Fin (n + 1), (A i l : ℂ) * zmodChar m k (e l)) *
            zmodChar m (-k) (e j) := by
        intro A
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc (m : ℂ) * (A i j : ℂ)
            = ∑ l : Fin (n + 1), (A i l : ℂ) * (if e l - e j = 0 then (m : ℂ) else 0) := by
              have hiff : ∀ l : Fin (n + 1), (e l - e j = 0) ↔ (l = j) := by
                intro l; rw [sub_eq_zero]; exact e.injective.eq_iff
              simp [hiff, mul_comm]
          _ = ∑ l : Fin (n + 1), (A i l : ℂ) * ∑ k : ZMod m, zmodChar m k (e l - e j) := by
              refine Finset.sum_congr rfl (fun l _ => ?_)
              have hcomm : ∀ k : ZMod m, zmodChar m k (e l - e j) = zmodChar m (e l - e j) k := by
                intro k; simp [zmodChar, mul_comm]
              simp_rw [hcomm, sum_zmodChar_eq]
          _ = ∑ l : Fin (n + 1), ∑ k : ZMod m, (A i l : ℂ) * zmodChar m k (e l) *
                zmodChar m (-k) (e j) := by
              refine Finset.sum_congr rfl (fun l _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [zmodChar_sub_right, zmodChar_neg_left, mul_assoc]
      have h1 := hinv H
      have h2 := hinv ((4 : ℝ) • (K * centeredWeight d * K))
      simp_rw [hH_char] at h1
      simp_rw [hRHS_char] at h2
      exact mul_left_cancel₀ hmC (h1.trans h2.symm)
    exact_mod_cast hC
  have hK_inj : ∀ v : Fin (n + 1) → ℝ, K.mulVec v = 0 → v = 0 := by
    intro v hv
    have hvC : ∀ k : ZMod m, (lam k : ℂ) * (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i)) = 0 := by
      intro k
      calc (lam k : ℂ) * (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i))
          = ∑ i : Fin (n + 1), (v i : ℂ) * ((lam k : ℂ) * zmodChar m k (e i)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i : Fin (n + 1), (v i : ℂ) * ∑ j : Fin (n + 1), (K i j : ℂ) * zmodChar m k (e j) := by
            simp_rw [hK_char]
        _ = ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), (K j i : ℂ) * (v i : ℂ)) * zmodChar m k (e j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [hK_sym i j]; ring
        _ = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            have hj := congrFun hv j
            have hjC : ∑ i : Fin (n + 1), (K j i : ℂ) * (v i : ℂ) = 0 := by
              exact_mod_cast hj
            rw [hjC, zero_mul]
    have hcoeff0 : ∀ k : ZMod m, ∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i) = 0 := by
      intro k
      have hlam_ne : lam k ≠ 0 := by
        by_cases hk : k = 0
        · subst hk; simp only [lam, ↓reduceIte]
          have hpos' : 0 < 1 + (n : ℝ) * a + u 0 - w0 / (m : ℝ) := by
            dsimp only [w0, m]; push_cast; exact hlam0_pos
          linarith
        · simp only [lam, hk, ↓reduceIte]
          have hneg' : 1 - y + u k < 0 := by
            dsimp only [y, w0, m]; push_cast; exact hlam_neg k hk
          exact hneg'.ne
      exact (mul_eq_zero.mp (hvC k)).resolve_left (Complex.ofReal_ne_zero.mpr hlam_ne)
    ext j
    have hvjC : (m : ℂ) * (v j : ℂ) = 0 := by
      calc (m : ℂ) * (v j : ℂ)
          = ∑ i : Fin (n + 1), (v i : ℂ) * (if e i - e j = 0 then (m : ℂ) else 0) := by
            have hiff : ∀ i : Fin (n + 1), (e i - e j = 0) ↔ (i = j) := by
              intro i; rw [sub_eq_zero]; exact e.injective.eq_iff
            simp [hiff, mul_comm]
        _ = ∑ i : Fin (n + 1), (v i : ℂ) * ∑ k : ZMod m, zmodChar m k (e i - e j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hcomm : ∀ k : ZMod m, zmodChar m k (e i - e j) = zmodChar m (e i - e j) k := by
              intro k; simp [zmodChar, mul_comm]
            simp_rw [hcomm, sum_zmodChar_eq]
        _ = ∑ k : ZMod m, (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i)) *
              zmodChar m (-k) (e j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [zmodChar_sub_right, zmodChar_neg_left, mul_assoc]
        _ = 0 := Finset.sum_eq_zero (fun k _ => by rw [hcoeff0 k, zero_mul])
    have : (v j : ℂ) = 0 := (mul_eq_zero.mp hvjC).resolve_left hmC
    exact_mod_cast this
  obtain ⟨hpsd, hrank⟩ := gram_psd_rank hK_sym (fun _ => hd0_pos) hK_inj hgram
  have hK1 : K.mulVec (fun _ => 1) = fun _ => lam 0 := by
    ext i
    have hC := hK_char 0 i
    simp only [zmodChar_zero_left, mul_one] at hC
    have hR : ∑ j : Fin (n + 1), K i j = lam 0 := by exact_mod_cast hC
    simpa [Matrix.mulVec, dotProduct] using hR
  have hH1 : H.mulVec (fun _ => 1) = 0 := gram_mulVec_one_eq_zero hK1 hgram
  have hnoref : NoReflection K := by
    intro i j hij
    have heij : e i ≠ e j := fun h => hij (e.injective h)
    obtain ⟨k0, hki, hkj, hck⟩ := circulant_noReflection a heven hneq hneq' (e i) (e j) heij
    refine ⟨e.symm k0, ?_, ?_, ?_⟩
    · intro h; apply hki; rw [← h, Equiv.apply_symm_apply]
    · intro h; apply hkj; rw [← h, Equiv.apply_symm_apply]
    · dsimp only [K]
      rw [Equiv.apply_symm_apply, ← neg_sub k0 (e i), ← neg_sub k0 (e j), hc_even, hc_even]
      exact hck
  exact ⟨K, ⟨hK_sym, hK_diag, hK_range, hpsd, hrank,
    ⟨fun _ => 1, fun _ => by norm_num, hH1⟩,
    ⟨d, fun _ => hd0_pos, hgram⟩⟩, hnoref⟩

def l1Norm {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : ℝ :=
  ∑ k : ZMod m, |u k|

lemma l1Norm_nonneg {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_sum_le_l1Norm {m : ℕ} [NeZero m] (u : ZMod m → ℝ) :
    |∑ k : ZMod m, u k| ≤ l1Norm u :=
  Finset.abs_sum_le_sum_abs u Finset.univ

lemma l1Norm_add_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun k _ => abs_add_le (u k) (v k))

lemma l1Norm_sub_comm {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (u - v) = l1Norm (v - u) := by
  unfold l1Norm
  refine Finset.sum_congr rfl (fun k _ => abs_sub_comm (u k) (v k))

lemma l1Norm_conv_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv u v) ≤ l1Norm u * l1Norm v := by
  unfold l1Norm conv
  calc ∑ k : ZMod m, |∑ r : ZMod m, u r * v (k - r)|
      ≤ ∑ k : ZMod m, ∑ r : ZMod m, |u r * v (k - r)| :=
        Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ r : ZMod m, ∑ k : ZMod m, |u r| * |v (k - r)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k _ => abs_mul _ _))
    _ = ∑ r : ZMod m, |u r| * ∑ k : ZMod m, |v (k - r)| := by
        refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
    _ = ∑ r : ZMod m, |u r| * ∑ k : ZMod m, |v k| := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        congr 1
        exact Equiv.sum_comp (Equiv.subRight r) (fun x => |v x|)
    _ = (∑ r : ZMod m, |u r|) * (∑ k : ZMod m, |v k|) := (Finset.sum_mul _ _ _).symm

lemma conv_comm {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) : conv u v = conv v u := by
  ext k
  unfold conv
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [mul_comm]

lemma conv_sub_left {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv (u - v) w = conv u w - conv v w := by
  ext k
  simp [conv, sub_mul, Finset.sum_sub_distrib]

lemma conv_add_left {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv (u + v) w = conv u w + conv v w := by
  ext k
  simp [conv, add_mul, Finset.sum_add_distrib]

lemma conv_add_right {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv u (v + w) = conv u v + conv u w := by
  rw [conv_comm, conv_add_left, conv_comm v u, conv_comm w u]

lemma conv_sub_right {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv u (v - w) = conv u v - conv u w := by
  rw [conv_comm, conv_sub_left, conv_comm v u, conv_comm w u]

lemma conv_sq_sub {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    conv u u - conv v v = conv (u - v) (u + v) := by
  rw [conv_sub_left, conv_add_right, conv_add_right, conv_comm v u]
  ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma conv_cube_sub {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    conv (conv u u) u - conv (conv v v) v =
      conv (conv u u) (u - v) + conv (conv u v) (u - v) + conv (conv v v) (u - v) := by
  have h1 : conv (conv u u) u - conv (conv v v) v =
      conv (conv u u) (u - v) + conv (conv u u - conv v v) v := by
    rw [conv_sub_right, conv_sub_left]
    ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h2 : conv (conv u u - conv v v) v =
      conv (conv u v) (u - v) + conv (conv v v) (u - v) := by
    rw [conv_sq_sub]
    ext k
    simp only [conv, Pi.add_apply, Pi.sub_apply]
    have hA : ∑ r : ZMod m, (∑ s : ZMod m, (u s - v s) * (u (r - s) + v (r - s))) * v (k - r) =
        ∑ s : ZMod m, (u s - v s) *
          ∑ r : ZMod m, (u (r - s) * v (k - r) + v (r - s) * v (k - r)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => by ring))
    rw [hA]
    have hB : ∀ s : ZMod m,
        ∑ r : ZMod m, (u (r - s) * v (k - r) + v (r - s) * v (k - r)) =
        conv u v (k - s) + conv v v (k - s) := by
      intro s
      rw [Finset.sum_add_distrib]
      congr 1 <;> {
        unfold conv
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        have : k - (t + s) = k - s - t := by ring
        rw [this]
      }
    simp_rw [hB, mul_add, Finset.sum_add_distrib]
    congr 1 <;> {
      rw [← Equiv.sum_comp (Equiv.subLeft k)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      exact mul_comm _ _
    }
  rw [h1, h2, add_assoc]

lemma l1Norm_conv_sq_sub_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv u u - conv v v) ≤ (l1Norm u + l1Norm v) * l1Norm (u - v) := by
  rw [conv_sq_sub]
  calc l1Norm (conv (u - v) (u + v))
      ≤ l1Norm (u - v) * l1Norm (u + v) := l1Norm_conv_le _ _
    _ ≤ l1Norm (u - v) * (l1Norm u + l1Norm v) :=
        mul_le_mul_of_nonneg_left (l1Norm_add_le u v) (l1Norm_nonneg _)
    _ = (l1Norm u + l1Norm v) * l1Norm (u - v) := mul_comm _ _

lemma l1Norm_conv_cube_sub_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv (conv u u) u - conv (conv v v) v) ≤
      (l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2) * l1Norm (u - v) := by
  rw [conv_cube_sub]
  have h1 := l1Norm_add_le (conv (conv u u) (u - v) + conv (conv u v) (u - v))
    (conv (conv v v) (u - v))
  have h2 := l1Norm_add_le (conv (conv u u) (u - v)) (conv (conv u v) (u - v))
  have ha : l1Norm (conv (conv u u) (u - v)) ≤ l1Norm u ^ 2 * l1Norm (u - v) := by
    calc l1Norm (conv (conv u u) (u - v))
        ≤ l1Norm (conv u u) * l1Norm (u - v) := l1Norm_conv_le _ _
      _ ≤ (l1Norm u * l1Norm u) * l1Norm (u - v) :=
          mul_le_mul_of_nonneg_right (l1Norm_conv_le u u) (l1Norm_nonneg _)
      _ = l1Norm u ^ 2 * l1Norm (u - v) := by ring
  have hb : l1Norm (conv (conv u v) (u - v)) ≤ l1Norm u * l1Norm v * l1Norm (u - v) :=
    (l1Norm_conv_le _ _).trans (mul_le_mul_of_nonneg_right (l1Norm_conv_le u v) (l1Norm_nonneg _))
  have hc : l1Norm (conv (conv v v) (u - v)) ≤ l1Norm v ^ 2 * l1Norm (u - v) := by
    calc l1Norm (conv (conv v v) (u - v))
        ≤ l1Norm (conv v v) * l1Norm (u - v) := l1Norm_conv_le _ _
      _ ≤ (l1Norm v * l1Norm v) * l1Norm (u - v) :=
          mul_le_mul_of_nonneg_right (l1Norm_conv_le v v) (l1Norm_nonneg _)
      _ = l1Norm v ^ 2 * l1Norm (u - v) := by ring
  linarith

/-! ### The Fixed-Point Operator Tmap on ZMod m → ℝ -/

noncomputable def w0Val {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : ℝ := ∑ k : ZMod m, u k

noncomputable def yVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  a + w0Val u / (m : ℝ)

noncomputable def sVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  (yVal a u + 2) / 2

noncomputable def p1Val (a : ℝ) : ℝ := (3 - 3 * a ^ 2) / 2
noncomputable def p2Val (a : ℝ) : ℝ := -3 * a / 2

noncomputable def denomVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  -p1Val a + (yVal a u + 2) * (1 - yVal a u)

noncomputable def Rvec {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  (p2Val a / (m : ℝ)) * conv u u k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv u u) u k

lemma Rvec_even {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) :
    ∀ k, Rvec a u (-k) = Rvec a u k := by
  intro k
  unfold Rvec
  rw [conv_even hu hu k, conv_even (conv_even hu hu) hu k]

noncomputable def Tmap {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  if k = 0 then
    -(1 + (m : ℝ) * phi a - phi (yVal a u) + Rvec a u 0) / p1Val a
  else if k = 1 ∨ k = -1 then
    (3 - 3 * a ^ 2) / (yVal a u + 2) - 2 * (1 - yVal a u) + Rvec a u 1 / (sVal a u * u 1)
  else
    (-sVal a u * (u k) ^ 2 + Rvec a u k) / denomVal a u

lemma Tmap_even {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) :
    ∀ k, Tmap a u (-k) = Tmap a u k := by
  intro k
  unfold Tmap
  have h1 : (-k = 1 ∨ -k = -1) ↔ (k = 1 ∨ k = -1) := by
    constructor
    · rintro (h | h)
      · right; exact neg_eq_iff_eq_neg.mp h
      · left; exact neg_inj.mp h
    · rintro (rfl | rfl)
      · right; rfl
      · left; simp
  by_cases hk0 : k = 0
  · simp only [hk0, neg_zero, ↓reduceIte]
  · have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
    by_cases hk1 : k = 1 ∨ k = -1
    · have hnk1 : -k = 1 ∨ -k = -1 := h1.mpr hk1
      simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte]
    · have hnk1 : ¬(-k = 1 ∨ -k = -1) := fun h => hk1 (h1.mp h)
      simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte, hu k, Rvec_even a hu k]

lemma Tmap_fixedPt_eqs {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ}
    (heven : ∀ k, u (-k) = u k)
    (hfix : Tmap a u = u)
    (hp1 : p1Val a ≠ 0)
    (hs : sVal a u ≠ 0)
    (hu1 : u 1 ≠ 0)
    (hden : denomVal a u ≠ 0) :
    (1 + (m : ℝ) * phi a - phi (yVal a u) + p1Val a * u 0 + Rvec a u 0 = 0) ∧
    (∀ k : ZMod m, k ≠ 0 →
      p1Val a * u k + Rvec a u k = sVal a u * (2 * (1 - yVal a u) * u k + (u k) ^ 2)) := by
  constructor
  · have h0 := congrFun hfix 0
    simp only [Tmap, ↓reduceIte] at h0
    have hmul := congrArg (· * p1Val a) h0
    rw [div_mul_cancel₀ _ hp1] at hmul
    linarith
  · intro k hk0
    by_cases hk1 : k = 1 ∨ k = -1
    · have h1_eq : Tmap a u 1 = u 1 := congrFun hfix 1
      have h1_ne0 : (1 : ZMod m) ≠ 0 := by
        rcases hk1 with rfl | rfl
        · exact hk0
        · exact fun h => hk0 (by simp [h])
      simp only [Tmap, h1_ne0, ↓reduceIte, true_or] at h1_eq
      have hy2 : yVal a u + 2 ≠ 0 := by
        intro h; apply hs; simp [sVal, h]
      have h1_res : p1Val a * u 1 + Rvec a u 1 =
          sVal a u * (2 * (1 - yVal a u) * u 1 + (u 1) ^ 2) := by
        have hmul := congrArg (· * (sVal a u * u 1)) h1_eq
        dsimp only [sVal, p1Val] at hmul ⊢
        field_simp [hy2, hu1] at hmul ⊢
        linarith
      rcases hk1 with rfl | rfl
      · exact h1_res
      · rw [heven 1, Rvec_even a heven 1]
        exact h1_res
    · have hk_eq := congrFun hfix k
      simp only [Tmap, hk0, hk1, ↓reduceIte] at hk_eq
      have hmul := congrArg (· * denomVal a u) hk_eq
      rw [div_mul_cancel₀ _ hden] at hmul
      have hden_eq : denomVal a u = -p1Val a + 2 * sVal a u * (1 - yVal a u) := by
        unfold denomVal sVal; ring
      rw [hden_eq] at hmul
      linarith

/-! ### Splitting sums on ZMod m for m ≥ 7 -/

lemma zmod_one_ne_zero {m : ℕ} (hm : 7 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

lemma zmod_one_ne_neg_one {m : ℕ} (hm : 7 ≤ m) : (1 : ZMod m) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have : (1 : ZMod m) + 1 = 0 := by
      calc (1 : ZMod m) + 1 = -1 + 1 := by rw [← h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

def tailSet (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun k => k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1)

lemma sum_split_even {m : ℕ} [NeZero m] (hm : 7 ≤ m) (f : ZMod m → ℝ)
    (heven : ∀ k, f (-k) = f k) :
    ∑ k : ZMod m, f k = f 0 + 2 * f 1 + ∑ k ∈ tailSet m, f k := by
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm
  have hn0 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h10
  have hdisj : Disjoint ({0, 1, -1} : Finset (ZMod m)) (tailSet m) := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hxt.1 rfl
    · exact hxt.2.1 rfl
    · exact hxt.2.2 rfl
  have hunion : ({0, 1, -1} : Finset (ZMod m)) ∪ tailSet m = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, tailSet,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  rw [← hunion, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ ({0, 1, -1} : Finset (ZMod m)), f k = f 0 + 2 * f 1 := by
    rw [Finset.sum_insert (by simp [h10.symm, hn0.symm])]
    rw [Finset.sum_insert (by simp [h1n])]
    rw [Finset.sum_singleton, heven 1]
    ring
  rw [hhead]

lemma pair_abs_le_l1Norm {m : ℕ} [NeZero m] {f : ZMod m → ℝ}
    (heven : ∀ k, f (-k) = f k) (k : ZMod m) (hkn : k ≠ -k) :
    2 * |f k| ≤ l1Norm f := by
  unfold l1Norm
  have hsub : ({k, -k} : Finset (ZMod m)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |f j|) hsub
    (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_pair hkn, heven k] at hle
  linarith

/-! ### General Elementary Contraction Theorem for Tmap on B_1(u₀, ρ) -/

def ModeBound {m : ℕ} (ρ : ℝ) (u : ZMod m → ℝ) : Prop :=
  ∀ k : ZMod m, k ≠ 0 → k = -k → |u k| ≤ ρ / 2

lemma abs_le_l1Norm {m : ℕ} [NeZero m] (v : ZMod m → ℝ) (k : ZMod m) :
    |v k| ≤ l1Norm v :=
  Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem Tmap_lipschitz_on_ball {m : ℕ} [NeZero m] (hm : 7 ≤ m)
    (a : ℝ) (ha : 1 ≤ a)
    (u₀ : ZMod m → ℝ) (hu₀_even : ∀ k, u₀ (-k) = u₀ k)
    (ρ : ℝ) (_hρ : 0 < ρ)
    (y_lo y_hi U u1_lo u1_hi denom_lo M2 S2_sq R_max R1_twice_max L : ℝ)
    (hylo_ge1 : 1 ≤ y_lo) (hylo_le : y_lo ≤ y_hi)
    (hy_lo_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → y_lo ≤ yVal a u)
    (hy_hi_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → yVal a u ≤ y_hi)
    (hU_bd : l1Norm u₀ + ρ ≤ U)
    (hu1_lo_pos : 0 < u1_lo)
    (hu1_lo_bd : u1_lo ≤ |u₀ 1| - ρ / 2)
    (hu1_hi_bd : |u₀ 1| + ρ / 2 ≤ u1_hi)
    (hden_pos : 0 < denom_lo)
    (hden_bd : denom_lo ≤ -p1Val a + (y_hi + 2) * (1 - y_hi))
    (hM2_nn : 0 ≤ M2)
    (hM2_bd : ∀ k ∈ tailSet m, |u₀ k| + ρ / 2 ≤ M2)
    (hS2_bd : M2 * ((∑ k ∈ tailSet m, |u₀ k|) + ρ) ≤ S2_sq)
    (hR_max_bd : (3 * a / (2 * (m : ℝ))) * U ^ 2 + (1 / (2 * (m : ℝ) ^ 2)) * U ^ 3 ≤ R_max)
    (hR1_bd : ∀ v, (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → 2 * |Rvec a v 1| ≤ R1_twice_max)
    (hp1_ge3 : 3 ≤ -p1Val a)
    (hL_bd :
      let s_lo := (y_lo + 2) / 2
      let s_hi := (y_hi + 2) / 2
      let L_s := (1 : ℝ) / (2 * (m : ℝ))
      let L_den := (1 + 2 * y_hi) / (m : ℝ)
      let L_g0m := ((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)
      let L_R := (3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)
      let L1_lead := ((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)
      let R_w := max ((1 : ℝ) / 3) (max (1 / (s_lo * u1_lo)) (1 / denom_lo))
      let L_comm := L_g0m / (-p1Val a) + 2 * L1_lead +
          R1_twice_max * L_s * u1_hi / (s_lo * u1_lo) ^ 2 +
          L_s * S2_sq / denom_lo +
          (s_hi * S2_sq + R_max) * L_den / denom_lo ^ 2 +
          R_w * L_R
      let L_D1 := R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2
      let L_D2 := s_hi * (2 * M2) / denom_lo
      L_comm + max L_D1 L_D2 ≤ L) :
    ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → ModeBound ρ u →
           (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → ModeBound ρ v →
           l1Norm (Tmap a u - Tmap a v) ≤ L * l1Norm (u - v) := by
  intro u v hu_ev hu_ball hu_self hv_ev hv_ball hv_self
  revert hL_bd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hp1_pos : 0 < -p1Val a := by linarith only [hp1_ge3]
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
  set D : ℝ := l1Norm (u - v)
  have hD_nn : 0 ≤ D := l1Norm_nonneg _
  have hu_norm : l1Norm u ≤ U := by
    have h1 : l1Norm u ≤ l1Norm (u - u₀) + l1Norm u₀ := by
      have h := l1Norm_add_le (u - u₀) u₀
      simpa using h
    linarith only [h1, hu_ball, hU_bd]
  have hv_norm : l1Norm v ≤ U := by
    have h1 : l1Norm v ≤ l1Norm (v - u₀) + l1Norm u₀ := by
      have h := l1Norm_add_le (v - u₀) u₀
      simpa using h
    linarith only [h1, hv_ball, hU_bd]
  have hU_nn : 0 ≤ U := le_trans (l1Norm_nonneg u) hu_norm
  set yu := yVal a u
  set yv := yVal a v
  have hyu_lo : y_lo ≤ yu := hy_lo_bd u hu_ev hu_ball
  have hyu_hi : yu ≤ y_hi := hy_hi_bd u hu_ev hu_ball
  have hyv_lo : y_lo ≤ yv := hy_lo_bd v hv_ev hv_ball
  have hyv_hi : yv ≤ y_hi := hy_hi_bd v hv_ev hv_ball
  have hy_diff : |yu - yv| ≤ D / (m : ℝ) := by
    have hsub : yu - yv = (∑ k : ZMod m, (u k - v k)) / (m : ℝ) := by
      dsimp only [yu, yv, yVal, w0Val]
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right (abs_sum_le_l1Norm (u - v)) hm_pos.le
  set s_lo := (y_lo + 2) / 2
  set s_hi := (y_hi + 2) / 2
  have hs_lo_pos : 0 < s_lo := by dsimp only [s_lo]; linarith only [hylo_ge1]
  have hs_hi_pos : 0 < s_hi := by dsimp only [s_hi]; linarith only [hylo_ge1, hylo_le]
  have hsu_lo : s_lo ≤ sVal a u := by dsimp only [s_lo, sVal]; linarith only [hyu_lo]
  have hsu_hi : sVal a u ≤ s_hi := by dsimp only [s_hi, sVal]; linarith only [hyu_hi]
  have hsv_lo : s_lo ≤ sVal a v := by dsimp only [s_lo, sVal]; linarith only [hyv_lo]
  have hsv_hi : sVal a v ≤ s_hi := by dsimp only [s_hi, sVal]; linarith only [hyv_hi]
  have hs_diff : |sVal a u - sVal a v| ≤ (1 / (2 * (m : ℝ))) * D := by
    have hsub : sVal a u - sVal a v = (yu - yv) / 2 := by dsimp only [sVal, yu, yv]; ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := div_le_div_of_nonneg_right hy_diff (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : D / (m : ℝ) / 2 = (1 / (2 * (m : ℝ))) * D := by ring
    linarith only [h1, h2]
  have hdenu_lo : denom_lo ≤ denomVal a u := by
    have hquad : (y_hi + 2) * (1 - y_hi) ≤ (yu + 2) * (1 - yu) := by
      nlinarith only [hylo_ge1, hyu_lo, hyu_hi]
    dsimp only [denomVal]; linarith only [hden_bd, hquad]
  have hdenv_lo : denom_lo ≤ denomVal a v := by
    have hquad : (y_hi + 2) * (1 - y_hi) ≤ (yv + 2) * (1 - yv) := by
      nlinarith only [hylo_ge1, hyv_lo, hyv_hi]
    dsimp only [denomVal]; linarith only [hden_bd, hquad]
  have hden_diff : |denomVal a u - denomVal a v| ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D := by
    have hsub : denomVal a u - denomVal a v = (yv - yu) * (1 + yu + yv) := by
      dsimp only [denomVal, yu, yv]; ring
    rw [hsub, abs_mul, abs_sub_comm yv yu]
    have h1 : |1 + yu + yv| ≤ 1 + 2 * y_hi := by
      rw [abs_of_nonneg (by linarith only [hylo_ge1, hyu_lo, hyv_lo])]
      linarith only [hyu_hi, hyv_hi]
    calc |yu - yv| * |1 + yu + yv|
        ≤ (D / (m : ℝ)) * (1 + 2 * y_hi) :=
          mul_le_mul hy_diff h1 (abs_nonneg _) (div_nonneg hD_nn hm_pos.le)
      _ = ((1 + 2 * y_hi) / (m : ℝ)) * D := by ring
  have hphi_diff : |phi yu - phi yv| ≤ (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) * D := by
    have hsub : phi yu - phi yv = (yv - yu) * ((yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2) := by
      unfold phi; ring
    rw [hsub, abs_mul, abs_sub_comm yv yu]
    have h1 : 0 ≤ (yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2 := by
      nlinarith only [hylo_ge1, hyu_lo, hyv_lo]
    have h2 : (yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2 ≤ (3 * y_hi ^ 2 - 3) / 2 := by
      nlinarith only [hylo_ge1, hyu_lo, hyu_hi, hyv_lo, hyv_hi]
    rw [abs_of_nonneg h1]
    calc |yu - yv| * ((yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2)
        ≤ (D / (m : ℝ)) * ((3 * y_hi ^ 2 - 3) / 2) :=
          mul_le_mul hy_diff h2 h1 (div_nonneg hD_nn hm_pos.le)
      _ = (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) * D := by ring
  have hu1_diff0 : 2 * |u 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (u - u₀) (-k) = (u - u₀) k := fun k => by
      simp only [Pi.sub_apply, hu_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hu_ball
  have hv1_diff0 : 2 * |v 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (v - u₀) (-k) = (v - u₀) k := fun k => by
      simp only [Pi.sub_apply, hv_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hv_ball
  have hu1_lo' : u1_lo ≤ |u 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (u 1); rw [abs_sub_comm] at h
    linarith only [h, hu1_diff0, hu1_lo_bd]
  have hv1_lo' : u1_lo ≤ |v 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (v 1); rw [abs_sub_comm] at h
    linarith only [h, hv1_diff0, hu1_lo_bd]
  have hu1_hi' : |u 1| ≤ u1_hi := by
    have h := abs_sub_abs_le_abs_sub (u 1) (u₀ 1)
    linarith only [h, hu1_diff0, hu1_hi_bd]
  have hR_norm_v : l1Norm (Rvec a v) ≤ R_max := by
    have hp2_abs : |p2Val a / (m : ℝ)| = 3 * a / (2 * (m : ℝ)) := by
      dsimp only [p2Val]
      have : -3 * a / 2 / (m : ℝ) = -(3 * a / (2 * (m : ℝ))) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hp3_abs : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = 1 / (2 * (m : ℝ) ^ 2) := by
      have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -(1 / (2 * (m : ℝ) ^ 2)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hsum : l1Norm (Rvec a v) ≤ (3 * a / (2 * (m : ℝ))) * l1Norm (conv v v) +
        (1 / (2 * (m : ℝ) ^ 2)) * l1Norm (conv (conv v v) v) := by
      unfold l1Norm Rvec
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      calc |(p2Val a / (m : ℝ)) * conv v v k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k|
          ≤ |(p2Val a / (m : ℝ)) * conv v v k| + |((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k| :=
            abs_add_le _ _
        _ = (3 * a / (2 * (m : ℝ))) * |conv v v k| +
            (1 / (2 * (m : ℝ) ^ 2)) * |conv (conv v v) v k| := by
            rw [abs_mul, abs_mul, hp2_abs, hp3_abs]
    have h2 : l1Norm (conv v v) ≤ U ^ 2 := by
      calc l1Norm (conv v v) ≤ l1Norm v * l1Norm v := l1Norm_conv_le v v
        _ ≤ U * U := mul_le_mul hv_norm hv_norm (l1Norm_nonneg v) hU_nn
        _ = U ^ 2 := by ring
    have h3 : l1Norm (conv (conv v v) v) ≤ U ^ 3 := by
      calc l1Norm (conv (conv v v) v) ≤ l1Norm (conv v v) * l1Norm v := l1Norm_conv_le _ _
        _ ≤ U ^ 2 * U := mul_le_mul h2 hv_norm (l1Norm_nonneg v) (sq_nonneg U)
        _ = U ^ 3 := by ring
    have hc1 : 0 ≤ 3 * a / (2 * (m : ℝ)) := by positivity
    have hc2 : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
    nlinarith only [hsum, h2, h3, hR_max_bd, hc1, hc2]
  have hR_lip : l1Norm (Rvec a u - Rvec a v) ≤
      ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D := by
    have hp2_abs : |p2Val a / (m : ℝ)| = 3 * a / (2 * (m : ℝ)) := by
      dsimp only [p2Val]
      have : -3 * a / 2 / (m : ℝ) = -(3 * a / (2 * (m : ℝ))) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hp3_abs : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = 1 / (2 * (m : ℝ) ^ 2) := by
      have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -(1 / (2 * (m : ℝ) ^ 2)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hsum : l1Norm (Rvec a u - Rvec a v) ≤
        (3 * a / (2 * (m : ℝ))) * l1Norm (conv u u - conv v v) +
        (1 / (2 * (m : ℝ) ^ 2)) * l1Norm (conv (conv u u) u - conv (conv v v) v) := by
      unfold l1Norm Rvec
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hrew : (p2Val a / (m : ℝ)) * conv u u k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv u u) u k -
          ((p2Val a / (m : ℝ)) * conv v v k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k) =
          (p2Val a / (m : ℝ)) * (conv u u k - conv v v k) +
          ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k) := by ring
      simp only [Pi.sub_apply]
      rw [hrew]
      calc |(p2Val a / (m : ℝ)) * (conv u u k - conv v v k) +
            ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k)|
          ≤ |(p2Val a / (m : ℝ)) * (conv u u k - conv v v k)| +
            |((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k)| :=
            abs_add_le _ _
        _ = (3 * a / (2 * (m : ℝ))) * |conv u u k - conv v v k| +
            (1 / (2 * (m : ℝ) ^ 2)) * |conv (conv u u) u k - conv (conv v v) v k| := by
            rw [abs_mul, abs_mul, hp2_abs, hp3_abs]
    have h2 : l1Norm (conv u u - conv v v) ≤ 2 * U * D := by
      calc l1Norm (conv u u - conv v v)
          ≤ (l1Norm u + l1Norm v) * D := l1Norm_conv_sq_sub_le u v
        _ ≤ (2 * U) * D := mul_le_mul_of_nonneg_right (by linarith only [hu_norm, hv_norm]) hD_nn
    have h3 : l1Norm (conv (conv u u) u - conv (conv v v) v) ≤ 3 * U ^ 2 * D := by
      have hsq : l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2 ≤ 3 * U ^ 2 := by
        have h1' : l1Norm u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (l1Norm_nonneg u) hu_norm 2
        have h2' : l1Norm u * l1Norm v ≤ U ^ 2 := by
          have hm' := mul_le_mul hu_norm hv_norm (l1Norm_nonneg v) hU_nn
          linarith only [hm', show U * U = U ^ 2 by ring]
        have h3' : l1Norm v ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (l1Norm_nonneg v) hv_norm 2
        linarith only [h1', h2', h3']
      calc l1Norm (conv (conv u u) u - conv (conv v v) v)
          ≤ (l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2) * D := l1Norm_conv_cube_sub_le u v
        _ ≤ (3 * U ^ 2) * D := mul_le_mul_of_nonneg_right hsq hD_nn
    have hc1 : 0 ≤ 3 * a / (2 * (m : ℝ)) := by positivity
    have hc2 : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
    nlinarith only [hsum, h2, h3, hc1, hc2]
  -- Split D = D0 + D1 + D2
  set D0 := |u 0 - v 0|
  set D1 := 2 * |u 1 - v 1|
  set D2 := ∑ k ∈ tailSet m, |u k - v k|
  have hD_split : D = D0 + D1 + D2 := by
    have hev : ∀ k, |(u - v) (-k)| = |(u - v) k| := fun k => by simp [hu_ev k, hv_ev k]
    exact sum_split_even hm (fun k => |(u - v) k|) hev
  have hD0_nn : 0 ≤ D0 := abs_nonneg _
  have hD1_nn : 0 ≤ D1 := by positivity
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set Rdiff0 := |Rvec a u 0 - Rvec a v 0|
  set Rdiff1 := 2 * |Rvec a u 1 - Rvec a v 1|
  set Rdiff2 := ∑ k ∈ tailSet m, |Rvec a u k - Rvec a v k|
  have hRdiff_split : l1Norm (Rvec a u - Rvec a v) = Rdiff0 + Rdiff1 + Rdiff2 := by
    have hev : ∀ k, |(Rvec a u - Rvec a v) (-k)| = |(Rvec a u - Rvec a v) k| := fun k => by
      simp [Rvec_even a hu_ev k, Rvec_even a hv_ev k]
    exact sum_split_even hm (fun k => |(Rvec a u - Rvec a v) k|) hev
  have hRdiff0_nn : 0 ≤ Rdiff0 := abs_nonneg _
  have hRdiff1_nn : 0 ≤ Rdiff1 := by positivity
  have hRdiff2_nn : 0 ≤ Rdiff2 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  -- Piece 0
  have hP0 : |Tmap a u 0 - Tmap a v 0| ≤
      (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) / (-p1Val a) * D + (1 / 3 : ℝ) * Rdiff0 := by
    have hsub : Tmap a u 0 - Tmap a v 0 =
        ((phi yu - phi yv) - (Rvec a u 0 - Rvec a v 0)) / p1Val a := by
      simp only [Tmap, ↓reduceIte, yu, yv]; ring
    rw [hsub, abs_div, abs_of_neg (by linarith only [hp1_pos] : p1Val a < 0)]
    have htri : |(phi yu - phi yv) - (Rvec a u 0 - Rvec a v 0)| ≤ |phi yu - phi yv| + Rdiff0 := by
      simpa [Rdiff0] using abs_sub (phi yu - phi yv) (Rvec a u 0 - Rvec a v 0)
    have hdiv := div_le_div_of_nonneg_right htri hp1_pos.le
    rw [add_div] at hdiv
    have h1 : |phi yu - phi yv| / (-p1Val a) ≤
        (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) / (-p1Val a) * D := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hphi_diff hp1_pos.le
    have h2 : Rdiff0 / (-p1Val a) ≤ (1 / 3 : ℝ) * Rdiff0 := by
      rw [div_eq_mul_inv, mul_comm]
      have hinv : (-p1Val a)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hp1_ge3
      exact mul_le_mul_of_nonneg_right hinv hRdiff0_nn
    linarith only [hdiv, h1, h2]
  -- Piece 1
  have hP1 : 2 * |Tmap a u 1 - Tmap a v 1| ≤
      2 * (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D +
      (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
      (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 +
      (1 / (s_lo * u1_lo)) * Rdiff1 := by
    have hrew : Tmap a u 1 - Tmap a v 1 =
        (((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
         ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv))) +
        (Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1)) := by
      simp only [Tmap, h10, ↓reduceIte, true_or, yu, yv]; ring
    rw [hrew]
    have htri := abs_add_le
      (((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) - ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv)))
      (Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1))
    have hlead : |((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
        ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv))| ≤
        (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D := by
      have hyu2 : 0 < yu + 2 := by linarith only [hylo_ge1, hyu_lo]
      have hyv2 : 0 < yv + 2 := by linarith only [hylo_ge1, hyv_lo]
      have hyl2 : 0 < y_lo + 2 := by linarith only [hylo_ge1]
      have hfac : ((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
          ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv)) =
          (yu - yv) * ((3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2) := by
        field_simp [hyu2.ne', hyv2.ne']; ring
      rw [hfac, abs_mul]
      have hpos_fac : 0 ≤ (3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2 := by
        have : 0 ≤ 3 * a ^ 2 - 3 := by nlinarith only [ha]
        positivity
      rw [abs_of_nonneg hpos_fac]
      have hle_fac : (3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2 ≤
          (3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2 := by
        have hnum : 0 ≤ 3 * a ^ 2 - 3 := by nlinarith only [ha]
        have hden : (y_lo + 2) ^ 2 ≤ (yu + 2) * (yv + 2) := by
          nlinarith only [hylo_ge1, hyu_lo, hyv_lo]
        have := div_le_div_of_nonneg_left hnum (sq_pos_of_pos hyl2) hden
        linarith only [this]
      calc |yu - yv| * ((3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2)
          ≤ (D / (m : ℝ)) * ((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) :=
            mul_le_mul hy_diff hle_fac hpos_fac (div_nonneg hD_nn hm_pos.le)
        _ = (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D := by ring
    have hsu_ge : s_lo * u1_lo ≤ |sVal a u * u 1| := by
      rw [abs_mul, abs_of_pos (by linarith only [hs_lo_pos, hsu_lo] : 0 < sVal a u)]
      exact mul_le_mul hsu_lo hu1_lo' hu1_lo_pos.le (by linarith only [hs_lo_pos, hsu_lo])
    have hsv_ge : s_lo * u1_lo ≤ |sVal a v * v 1| := by
      rw [abs_mul, abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v)]
      exact mul_le_mul hsv_lo hv1_lo' hu1_lo_pos.le (by linarith only [hs_lo_pos, hsv_lo])
    have hsu_ne : sVal a u * u 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos hs_lo_pos hu1_lo_pos) hsu_ge)
    have hsv_ne : sVal a v * v 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos hs_lo_pos hu1_lo_pos) hsv_ge)
    have hq_rew : Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1) =
        (Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1) +
        Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
          ((sVal a u * u 1) * (sVal a v * v 1)) := by
      have h1' := left_ne_zero_of_mul hsu_ne
      have h2' := right_ne_zero_of_mul hsu_ne
      have h3' := left_ne_zero_of_mul hsv_ne
      have h4' := right_ne_zero_of_mul hsv_ne
      field_simp [h1', h2', h3', h4']; ring
    have hprod_ge : (s_lo * u1_lo) ^ 2 ≤ |(sVal a u * u 1) * (sVal a v * v 1)| := by
      rw [abs_mul, sq]
      exact mul_le_mul hsu_ge hsv_ge (mul_pos hs_lo_pos hu1_lo_pos).le (abs_nonneg _)
    have hq1 : |(Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1)| ≤
        |Rvec a u 1 - Rvec a v 1| / (s_lo * u1_lo) := by
      rw [abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hs_lo_pos hu1_lo_pos) hsu_ge
    have hq2 : |Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
        ((sVal a u * u 1) * (sVal a v * v 1))| ≤
        |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) / (s_lo * u1_lo) ^ 2 := by
      rw [abs_div, abs_mul]
      have hnum : |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)| ≤
          (1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1| := by
        calc |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)|
            ≤ |(sVal a v - sVal a u) * u 1| + |sVal a v * (v 1 - u 1)| := abs_add_le _ _
          _ = |sVal a u - sVal a v| * |u 1| + sVal a v * |u 1 - v 1| := by
              rw [abs_mul, abs_mul, abs_sub_comm (sVal a v), abs_sub_comm (v 1),
                abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v)]
          _ ≤ (1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1| := by
              have ha' := mul_le_mul hs_diff hu1_hi' (abs_nonneg _) (by positivity)
              have hb' := mul_le_mul_of_nonneg_right hsv_hi (abs_nonneg (u 1 - v 1))
              linarith only [ha', hb']
      have hmul_num := mul_le_mul_of_nonneg_left hnum (abs_nonneg (Rvec a v 1))
      calc |Rvec a v 1| * |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)| /
              |(sVal a u * u 1) * (sVal a v * v 1)|
          ≤ |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
              |(sVal a u * u 1) * (sVal a v * v 1)| :=
            div_le_div_of_nonneg_right hmul_num (abs_nonneg _)
        _ ≤ |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
              (s_lo * u1_lo) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (by
              have : 0 ≤ u1_hi := le_trans (abs_nonneg _) hu1_hi'; positivity))
              (sq_pos_of_pos (mul_pos hs_lo_pos hu1_lo_pos)) hprod_ge
    have hR1v : 2 * |Rvec a v 1| ≤ R1_twice_max := hR1_bd v hv_ev hv_ball
    have hq_tot : 2 * |Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1)| ≤
        (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
        (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 +
        (1 / (s_lo * u1_lo)) * Rdiff1 := by
      rw [hq_rew]
      have hqt := abs_add_le ((Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1))
        (Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
          ((sVal a u * u 1) * (sVal a v * v 1)))
      have hden_pos2 : 0 < (s_lo * u1_lo) ^ 2 := sq_pos_of_pos (mul_pos hs_lo_pos hu1_lo_pos)
      have h2q2 : 2 * (|Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
          (s_lo * u1_lo) ^ 2) ≤
          (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
          (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 := by
        have hfac : 2 * (|Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
            (s_lo * u1_lo) ^ 2) =
            (2 * |Rvec a v 1|) * ((1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1) /
            (s_lo * u1_lo) ^ 2 := by dsimp only [D1]; ring
        rw [hfac]
        have hrhs : (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
            (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 =
            R1_twice_max * ((1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1) /
            (s_lo * u1_lo) ^ 2 := by ring
        rw [hrhs]
        have hbr_nn : 0 ≤ (1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1 := by
          have : 0 ≤ u1_hi := le_trans (abs_nonneg _) hu1_hi'; positivity
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR1v hbr_nn) hden_pos2.le
      have h2q1 : 2 * (|Rvec a u 1 - Rvec a v 1| / (s_lo * u1_lo)) =
          (1 / (s_lo * u1_lo)) * Rdiff1 := by dsimp only [Rdiff1]; ring
      linarith only [hqt, hq1, hq2, h2q1, h2q2]
    linarith only [htri, hlead, hq_tot]
  -- Piece >= 2
  have htail_uk : ∀ k ∈ tailSet m, |u k| ≤ M2 := by
    intro k hk
    by_cases hke : k = -k
    · have h := hu_self k (Finset.mem_filter.mp hk).2.1 hke
      linarith only [h, hM2_bd k hk, abs_nonneg (u₀ k)]
    · have hev : ∀ j, (u - u₀) (-j) = (u - u₀) j := fun j => by
        simp only [Pi.sub_apply, hu_ev j, hu₀_even j]
      have hdiff : 2 * |u k - u₀ k| ≤ ρ := (pair_abs_le_l1Norm hev k hke).trans hu_ball
      linarith only [hdiff, abs_sub_abs_le_abs_sub (u k) (u₀ k), hM2_bd k hk]
  have htail_vk : ∀ k ∈ tailSet m, |v k| ≤ M2 := by
    intro k hk
    by_cases hke : k = -k
    · have h := hv_self k (Finset.mem_filter.mp hk).2.1 hke
      linarith only [h, hM2_bd k hk, abs_nonneg (u₀ k)]
    · have hev : ∀ j, (v - u₀) (-j) = (v - u₀) j := fun j => by
        simp only [Pi.sub_apply, hv_ev j, hu₀_even j]
      have hdiff : 2 * |v k - u₀ k| ≤ ρ := (pair_abs_le_l1Norm hev k hke).trans hv_ball
      linarith only [hdiff, abs_sub_abs_le_abs_sub (v k) (u₀ k), hM2_bd k hk]
  have htail_vsum : ∑ k ∈ tailSet m, |v k| ≤ (∑ k ∈ tailSet m, |u₀ k|) + ρ := by
    have h1 : ∑ k ∈ tailSet m, |v k| ≤ (∑ k ∈ tailSet m, |u₀ k|) + ∑ k ∈ tailSet m, |v k - u₀ k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have h := abs_sub_abs_le_abs_sub (v k) (u₀ k); linarith only [h]
    have h2 : ∑ k ∈ tailSet m, |v k - u₀ k| ≤ l1Norm (v - u₀) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    linarith only [h1, h2, hv_ball]
  have htail_vsq : ∑ k ∈ tailSet m, (v k) ^ 2 ≤ S2_sq := by
    have h1 : ∑ k ∈ tailSet m, (v k) ^ 2 ≤ M2 * ∑ k ∈ tailSet m, |v k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (htail_vk k hk) (abs_nonneg _)
    have h2 : M2 * ∑ k ∈ tailSet m, |v k| ≤ M2 * ((∑ k ∈ tailSet m, |u₀ k|) + ρ) :=
      mul_le_mul_of_nonneg_left htail_vsum hM2_nn
    linarith only [h1, h2, hS2_bd]
  have hP2 : ∑ k ∈ tailSet m, |Tmap a u k - Tmap a v k| ≤
      ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
      (s_hi * (2 * M2) / denom_lo) * D2 +
      ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D +
      (1 / denom_lo) * Rdiff2 := by
    have hdenu_pos : 0 < denomVal a u := lt_of_lt_of_le hden_pos hdenu_lo
    have hdenv_pos : 0 < denomVal a v := lt_of_lt_of_le hden_pos hdenv_lo
    have hterm : ∀ k ∈ tailSet m, |Tmap a u k - Tmap a v k| ≤
        ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
          |Rvec a u k - Rvec a v k|) / denom_lo +
        (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
      intro k hk
      have hk_mem := (Finset.mem_filter.mp hk).2
      have hk0 : k ≠ 0 := hk_mem.1
      have hk1 : ¬(k = 1 ∨ k = -1) := by
        rintro (rfl | rfl)
        · exact hk_mem.2.1 rfl
        · exact hk_mem.2.2 rfl
      have hrew : Tmap a u k - Tmap a v k =
          ((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u +
          (-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
            (denomVal a u * denomVal a v) := by
        simp only [Tmap, hk0, hk1, ↓reduceIte]
        field_simp [hdenu_pos.ne', hdenv_pos.ne']; ring
      rw [hrew]
      have htri := abs_add_le
        (((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u)
        ((-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
          (denomVal a u * denomVal a v))
      have hA : |((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u| ≤
          ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k|) / denom_lo := by
        rw [abs_div, abs_of_pos hdenu_pos]
        have hnum_rew : (-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k) =
            (sVal a v - sVal a u) * (v k) ^ 2 + (-sVal a u) * ((u k - v k) * (u k + v k)) +
            (Rvec a u k - Rvec a v k) := by ring
        have hnum_le : |(-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)| ≤
            (1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k| := by
          rw [hnum_rew]
          have h1 := abs_add_le ((sVal a v - sVal a u) * (v k) ^ 2 + (-sVal a u) * ((u k - v k) * (u k + v k)))
            (Rvec a u k - Rvec a v k)
          have h2 := abs_add_le ((sVal a v - sVal a u) * (v k) ^ 2) ((-sVal a u) * ((u k - v k) * (u k + v k)))
          have hp1 : |(sVal a v - sVal a u) * (v k) ^ 2| ≤ (1 / (2 * (m : ℝ))) * D * (v k) ^ 2 := by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (sq_nonneg (v k))]
            exact mul_le_mul_of_nonneg_right hs_diff (sq_nonneg _)
          have hp2 : |(-sVal a u) * ((u k - v k) * (u k + v k))| ≤ s_hi * (2 * M2) * |u k - v k| := by
            rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hs_lo_pos, hsu_lo] : 0 < sVal a u), abs_mul]
            have huv : |u k + v k| ≤ 2 * M2 := by
              have h := abs_add_le (u k) (v k)
              have hu' := htail_uk k hk
              have hv' := htail_vk k hk
              linarith only [h, hu', hv']
            have hmul : sVal a u * (|u k - v k| * |u k + v k|) ≤ s_hi * (|u k - v k| * (2 * M2)) := by
              have h1' : |u k - v k| * |u k + v k| ≤ |u k - v k| * (2 * M2) :=
                mul_le_mul_of_nonneg_left huv (abs_nonneg _)
              exact mul_le_mul hsu_hi h1' (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs_hi_pos.le
            linarith only [hmul, show s_hi * (|u k - v k| * (2 * M2)) = s_hi * (2 * M2) * |u k - v k| by ring]
          linarith only [h1, h2, hp1, hp2]
        calc |(-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)| / denomVal a u
            ≤ ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
                |Rvec a u k - Rvec a v k|) / denomVal a u :=
              div_le_div_of_nonneg_right hnum_le hdenu_pos.le
          _ ≤ ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
                |Rvec a u k - Rvec a v k|) / denom_lo :=
              div_le_div_of_nonneg_left
                (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hD_nn) (sq_nonneg _))
                  (mul_nonneg (mul_nonneg hs_hi_pos.le (mul_nonneg (by norm_num) hM2_nn)) (abs_nonneg _)))
                  (abs_nonneg _))
                hden_pos hdenu_lo
      have hB : |(-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
          (denomVal a u * denomVal a v)| ≤
          (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hdenu_pos hdenv_pos), abs_sub_comm (denomVal a v)]
        have hnum1 : |-sVal a v * (v k) ^ 2 + Rvec a v k| ≤ s_hi * (v k) ^ 2 + |Rvec a v k| := by
          calc |-sVal a v * (v k) ^ 2 + Rvec a v k|
              ≤ |-sVal a v * (v k) ^ 2| + |Rvec a v k| := abs_add_le _ _
            _ = sVal a v * (v k) ^ 2 + |Rvec a v k| := by
                rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v), abs_of_nonneg (sq_nonneg _)]
            _ ≤ s_hi * (v k) ^ 2 + |Rvec a v k| := by
                have h := mul_le_mul_of_nonneg_right hsv_hi (sq_nonneg (v k)); linarith only [h]
        have hsR_nn : 0 ≤ s_hi * (v k) ^ 2 + |Rvec a v k| :=
          add_nonneg (mul_nonneg hs_hi_pos.le (sq_nonneg _)) (abs_nonneg _)
        have hnum : |-sVal a v * (v k) ^ 2 + Rvec a v k| * |denomVal a u - denomVal a v| ≤
            (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) :=
          mul_le_mul hnum1 hden_diff (abs_nonneg _) hsR_nn
        have hden_ge : denom_lo ^ 2 ≤ denomVal a u * denomVal a v := by
          rw [sq]; exact mul_le_mul hdenu_lo hdenv_lo hden_pos.le hdenu_pos.le
        have h12y_nn : 0 ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D :=
          mul_nonneg (div_nonneg (by linarith only [hylo_ge1, hylo_le]) hm_pos.le) hD_nn
        calc |-sVal a v * (v k) ^ 2 + Rvec a v k| * |denomVal a u - denomVal a v| /
                (denomVal a u * denomVal a v)
            ≤ (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) /
                (denomVal a u * denomVal a v) :=
              div_le_div_of_nonneg_right hnum (mul_pos hdenu_pos hdenv_pos).le
          _ ≤ (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg hsR_nn h12y_nn) (sq_pos_of_pos hden_pos) hden_ge
      linarith only [htri, hA, hB]
    have hsum := Finset.sum_le_sum hterm
    have hsum_R : ∑ k ∈ tailSet m, |Rvec a v k| ≤ R_max :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
        hR_norm_v
    have hsum_eval :
        ∑ k ∈ tailSet m,
          (((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k|) / denom_lo +
          (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2) =
        ((1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) +
          s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo +
        (s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k|) *
          (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul,
        D2, Rdiff2]
    rw [hsum_eval] at hsum
    have h1 : ((1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) +
          s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo ≤
        ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
        (s_hi * (2 * M2) / denom_lo) * D2 + (1 / denom_lo) * Rdiff2 := by
      have hnum : (1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) ≤
          (1 / (2 * (m : ℝ))) * D * S2_sq :=
        mul_le_mul_of_nonneg_left htail_vsq (by positivity)
      have hdiv := div_le_div_of_nonneg_right (by linarith only [hnum] :
        (1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) + s_hi * (2 * M2) * D2 + Rdiff2 ≤
        (1 / (2 * (m : ℝ))) * D * S2_sq + s_hi * (2 * M2) * D2 + Rdiff2) hden_pos.le
      have heq : ((1 / (2 * (m : ℝ))) * D * S2_sq + s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo =
          ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
          (s_hi * (2 * M2) / denom_lo) * D2 + (1 / denom_lo) * Rdiff2 := by ring
      linarith only [hdiv, heq]
    have h2 : (s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k|) *
          (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 ≤
        ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D := by
      have hbr : s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k| ≤
          s_hi * S2_sq + R_max := by
        have hm' := mul_le_mul_of_nonneg_left htail_vsq hs_hi_pos.le
        linarith only [hm', hsum_R]
      have hfac_nn : 0 ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D :=
        mul_nonneg (div_nonneg (by linarith only [hylo_ge1, hylo_le]) hm_pos.le) hD_nn
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbr hfac_nn) (sq_nonneg denom_lo)
      have heq : (s_hi * S2_sq + R_max) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 =
          ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D := by ring
      linarith only [hdiv, heq]
    linarith only [hsum, h1, h2]
  -- Combine all three pieces
  have hT_split : l1Norm (Tmap a u - Tmap a v) =
      |Tmap a u 0 - Tmap a v 0| + 2 * |Tmap a u 1 - Tmap a v 1| +
      ∑ k ∈ tailSet m, |Tmap a u k - Tmap a v k| := by
    have hev : ∀ k, |(Tmap a u - Tmap a v) (-k)| = |(Tmap a u - Tmap a v) k| := fun k => by
      simp only [Pi.sub_apply, Tmap_even a hu_ev k, Tmap_even a hv_ev k]
    exact sum_split_even hm (fun k => |(Tmap a u - Tmap a v) k|) hev
  set R_w := max ((1 : ℝ) / 3) (max (1 / (s_lo * u1_lo)) (1 / denom_lo))
  have hRw_nn : 0 ≤ R_w := le_trans (by norm_num) (le_max_left _ _)
  have hR_comb : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
      R_w * (((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D) := by
    have h1 : (1 / 3 : ℝ) * Rdiff0 ≤ R_w * Rdiff0 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hRdiff0_nn
    have h2 : (1 / (s_lo * u1_lo)) * Rdiff1 ≤ R_w * Rdiff1 :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hRdiff1_nn
    have h3 : (1 / denom_lo) * Rdiff2 ≤ R_w * Rdiff2 :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hRdiff2_nn
    have hsum : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
        R_w * l1Norm (Rvec a u - Rvec a v) := by
      rw [hRdiff_split]; linarith only [h1, h2, h3]
    exact hsum.trans (mul_le_mul_of_nonneg_left hR_lip hRw_nn)
  set L_D1 := R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2
  set L_D2 := s_hi * (2 * M2) / denom_lo
  have hD_comb : L_D1 * D1 + L_D2 * D2 ≤ max L_D1 L_D2 * D := by
    have hmax_nn : 0 ≤ max L_D1 L_D2 := by
      have : 0 ≤ L_D2 := by dsimp only [L_D2]; positivity
      exact le_trans this (le_max_right _ _)
    have h1 : L_D1 * D1 ≤ max L_D1 L_D2 * D1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hD1_nn
    have h2 : L_D2 * D2 ≤ max L_D1 L_D2 * D2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hD2_nn
    have h0 : 0 ≤ max L_D1 L_D2 * D0 := mul_nonneg hmax_nn hD0_nn
    rw [hD_split]; linarith only [h0, h1, h2]
  intro hL_bd
  have hL_mul := mul_le_mul_of_nonneg_right hL_bd hD_nn
  rw [hT_split]
  have hR_comb' : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
      R_w * ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D := by
    linarith only [hR_comb, show R_w * (((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D) =
      R_w * ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D by ring]
  linarith only [hP0, hP1, hP2, hR_comb', hD_comb, hL_mul]

/-- Banach Fixed Point Theorem on the closed ball of even functions in ℓ¹(ZMod m). -/
theorem exists_fixedPt_Tmap {m : ℕ} [NeZero m]
    (a : ℝ) (u₀ : ZMod m → ℝ) (hu₀_even : ∀ k, u₀ (-k) = u₀ k)
    (ρ L : ℝ) (hρ : 0 < ρ) (hL_nn : 0 ≤ L) (hL_lt : L < 1)
    (hstep : l1Norm (Tmap a u₀ - u₀) ≤ (1 - L) * ρ)
    (hself₀ : ModeBound ρ u₀)
    (hselfMap : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ →
      ModeBound ρ u → ModeBound ρ (Tmap a u))
    (hlip : ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → ModeBound ρ u →
                   (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → ModeBound ρ v →
                   l1Norm (Tmap a u - Tmap a v) ≤ L * l1Norm (u - v)) :
    ∃ u : ZMod m → ℝ, (∀ k, u (-k) = u k) ∧ l1Norm (u - u₀) ≤ ρ ∧ Tmap a u = u := by
  let E := PiLp 1 (fun _ : ZMod m => ℝ)
  have hnorm_eq : ∀ x : E, ‖x‖ = l1Norm (fun k => x k) := by
    intro x
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [l1Norm]
  have hdist_eq : ∀ x y : E, dist x y = l1Norm (fun k => x k - y k) := by
    intro x y
    rw [dist_eq_norm, hnorm_eq]
    rfl
  let x₀ : E := WithLp.toLp 1 u₀
  let S : Set E := {x | (∀ k : ZMod m, x (-k) = x k) ∧ dist x x₀ ≤ ρ ∧ ModeBound ρ (fun k => x k)}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : E | ∀ k : ZMod m, x (-k) = x k} := by
      have : {x : E | ∀ k : ZMod m, x (-k) = x k} =
          ⋂ k : ZMod m, {x : E | x (-k) = x k} := by ext x; simp
      rw [this]
      exact isClosed_iInter (fun k => isClosed_eq (PiLp.continuous_apply 1 _ (-k))
        (PiLp.continuous_apply 1 _ k))
    have h2 : IsClosed {x : E | dist x x₀ ≤ ρ} := Metric.isClosed_closedBall
    have h3 : IsClosed {x : E | ModeBound ρ (fun k => x k)} := by
      have he : {x : E | ModeBound ρ (fun k => x k)} =
          ⋂ (k : ZMod m) (_ : k ≠ 0) (_ : k = -k), {x : E | |x k| ≤ ρ/2} := by
        ext x; simp [ModeBound]
      rw [he]
      exact isClosed_iInter (fun k => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
        isClosed_le ((PiLp.continuous_apply 1 _ k).abs) continuous_const)))
    exact h1.inter (h2.inter h3)
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hx₀_mem : x₀ ∈ S := ⟨hu₀_even, by rw [dist_self]; exact hρ.le, hself₀⟩
  have : Nonempty S := ⟨⟨x₀, hx₀_mem⟩⟩
  let f : S → S := fun ⟨x, hx⟩ =>
    ⟨WithLp.toLp 1 (Tmap a (fun k => x k)), by
      have hball : l1Norm ((fun k => x k) - u₀) ≤ ρ := by
        have := hx.2.1
        rwa [hdist_eq] at this
      refine ⟨Tmap_even a hx.1, ?_, hselfMap _ hx.1 hball hx.2.2⟩
      rw [hdist_eq]
      change l1Norm (Tmap a (fun k => x k) - u₀) ≤ ρ
      have htri : l1Norm (Tmap a (fun k => x k) - u₀) ≤
          l1Norm (Tmap a (fun k => x k) - Tmap a u₀) + l1Norm (Tmap a u₀ - u₀) := by
        have h := l1Norm_add_le (Tmap a (fun k => x k) - Tmap a u₀) (Tmap a u₀ - u₀)
        simpa [sub_add_sub_cancel] using h
      have hball0 : l1Norm (u₀ - u₀) ≤ ρ := by
        simp [l1Norm, hρ.le]
      have hl := hlip (fun k => x k) u₀ hx.1 hball hx.2.2 hu₀_even hball0 hself₀
      have hl' : L * l1Norm ((fun k => x k) - u₀) ≤ L * ρ :=
        mul_le_mul_of_nonneg_left hball hL_nn
      linarith⟩
  let K : NNReal := ⟨L, hL_nn⟩
  have hK : K < 1 := by exact_mod_cast hL_lt
  have hcontr : ContractingWith K f := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul (fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_)⟩
    change dist (WithLp.toLp 1 (Tmap a (fun k => x k))) (WithLp.toLp 1 (Tmap a (fun k => y k))) ≤
      (K : ℝ) * dist x y
    rw [hdist_eq, hdist_eq]
    have hbx : l1Norm ((fun k => x k) - u₀) ≤ ρ := by have := hx.2.1; rwa [hdist_eq] at this
    have hby : l1Norm ((fun k => y k) - u₀) ≤ ρ := by have := hy.2.1; rwa [hdist_eq] at this
    exact hlip (fun k => x k) (fun k => y k) hx.1 hbx hx.2.2 hy.1 hby hy.2.2
  let fp := ContractingWith.fixedPoint f hcontr
  have hfp := ContractingWith.fixedPoint_isFixedPt hcontr
  refine ⟨fun k => fp.1 k, fp.2.1, ?_, ?_⟩
  · have := fp.2.2.1; rwa [hdist_eq] at this
  · ext k
    have := congrArg (fun z : S => z.1 k) hfp
    exact this

lemma sqrt3_bounds : (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173206 / 100000 : ℝ) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

def oneHarm {m : ℕ} (c : ℝ) (k : ZMod m) : ℝ :=
  if k = 1 ∨ k = -1 then c else 0

lemma neg_mem_pair_iff {m : ℕ} (a k : ZMod m) :
    (-k = a ∨ -k = -a) ↔ (k = a ∨ k = -a) := by
  constructor
  · rintro (h | h)
    · right; exact neg_eq_iff_eq_neg.mp h
    · left; exact neg_inj.mp h
  · rintro (rfl | rfl)
    · right; rfl
    · left; exact neg_neg a

lemma oneHarm_even {m : ℕ} (c : ℝ) : ∀ k : ZMod m, oneHarm c (-k) = oneHarm c k := by
  intro k
  unfold oneHarm
  simp only [neg_mem_pair_iff]

lemma zmod_ne_of_lt {m : ℕ} (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact hab this

lemma zmod_ne_neg_of_add_lt {m : ℕ} (a b : ℕ) (h0 : 0 < a + b) (hlt : a + b < m) :
    (a : ZMod m) ≠ -(b : ZMod m) := by
  intro h
  have hsum : ((a + b : ℕ) : ZMod m) = 0 := by
    push_cast; rw [h]; ring
  rw [ZMod.natCast_eq_zero_iff] at hsum
  have := Nat.le_of_dvd h0 hsum
  omega

lemma oneHarm_w0 {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) :
    w0Val (oneHarm (m := m) c) = 2 * c := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold w0Val oneHarm
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : ZMod m => k = 1 ∨ k = -1) = {1, -1} := by
    ext k; simp
  rw [hfilt, Finset.sum_pair h1n]; ring

lemma oneHarm_l1Norm {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) :
    l1Norm (oneHarm (m := m) c) = 2 * |c| := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold l1Norm oneHarm
  have hterm : ∀ k : ZMod m, |if k = 1 ∨ k = -1 then c else 0| =
      if k = 1 ∨ k = -1 then |c| else 0 := by
    intro k; split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : ZMod m => k = 1 ∨ k = -1) = {1, -1} := by
    ext k; simp
  rw [hfilt, Finset.sum_pair h1n]; ring

lemma oneHarm_conv_sq {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) (k : ZMod m) :
    conv (oneHarm c) (oneHarm c) k =
      if k = 0 then 2 * c ^ 2 else if k = 2 ∨ k = -2 then c ^ 2 else 0 := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold conv oneHarm
  have hsum : ∑ r : ZMod m, (if r = 1 ∨ r = -1 then c else 0) *
      (if k - r = 1 ∨ k - r = -1 then c else 0) =
      c * (if k - 1 = 1 ∨ k - 1 = -1 then c else 0) +
      c * (if k - (-1) = 1 ∨ k - (-1) = -1 then c else 0) := by
    have hfilt : ∀ r : ZMod m, (if r = 1 ∨ r = -1 then c else 0) *
        (if k - r = 1 ∨ k - r = -1 then c else 0) =
        if r = 1 ∨ r = -1 then c * (if k - r = 1 ∨ k - r = -1 then c else 0) else 0 := by
      intro r; split_ifs <;> simp
    simp_rw [hfilt, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun r : ZMod m => r = 1 ∨ r = -1) = {1, -1} := by
      ext r; simp
    rw [hf, Finset.sum_pair h1n]
  rw [hsum]
  have h1 : (k - 1 = 1) ↔ (k = 2) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = 1 + 1 := by rw [h]
        _ = 2 := by norm_num
    · rw [h]; norm_num
  have h2 : (k - 1 = -1) ↔ (k = 0) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = -1 + 1 := by rw [h]
        _ = 0 := by ring
    · rw [h]; ring
  have h3 : (k - (-1) = 1) ↔ (k = 0) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    · rw [h]; ring
  have h4 : (k - (-1) = -1) ↔ (k = -2) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = -1 - 1 := by rw [h]
        _ = -2 := by norm_num
    · rw [h]; norm_num
  simp only [h1, h2, h3, h4]
  have h20 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_ne_of_lt (m := m) 2 0 (by omega) (by omega) (by decide)
  have hn20 : (-2 : ZMod m) ≠ 0 := neg_ne_zero.mpr h20
  have h2n2 : (2 : ZMod m) ≠ -2 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
  by_cases hk0 : k = 0
  · subst hk0; simp [h20.symm, hn20.symm]; ring
  · by_cases hk2 : k = 2
    · subst hk2; simp [h20, h2n2]; ring
    · by_cases hkn2 : k = -2
      · subst hkn2; simp [hn20, h2n2.symm]; ring
      · simp [hk0, hk2, hkn2]

lemma oneHarm_conv_cube {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) (k : ZMod m) :
    conv (conv (oneHarm c) (oneHarm c)) (oneHarm c) k =
      if k = 1 ∨ k = -1 then 3 * c ^ 3 else if k = 3 ∨ k = -3 then c ^ 3 else 0 := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  change ∑ r : ZMod m, conv (oneHarm c) (oneHarm c) r * oneHarm c (k - r) = _
  simp_rw [oneHarm_conv_sq hm c]
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  have hfilt : ∀ r : ZMod m,
      (if k - r = 0 then 2 * c ^ 2 else if k - r = 2 ∨ k - r = -2 then c ^ 2 else 0) *
        oneHarm c r =
      if r = 1 ∨ r = -1 then
        (if k - r = 0 then 2 * c ^ 2 else if k - r = 2 ∨ k - r = -2 then c ^ 2 else 0) * c
      else 0 := by
    intro r; unfold oneHarm; split_ifs <;> simp
  simp_rw [hfilt, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun r : ZMod m => r = 1 ∨ r = -1) = {1, -1} := by
    ext r; simp
  rw [hf, Finset.sum_pair h1n]
  have h_eq1 : (k - 1 = 0) ↔ (k = 1) := sub_eq_zero
  have h_eq2 : (k - 1 = 2) ↔ (k = 3) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = 2 + 1 := by rw [h]
        _ = 3 := by norm_num
    · rw [h]; norm_num
  have h_eq3 : (k - 1 = -2) ↔ (k = -1) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = -2 + 1 := by rw [h]
        _ = -1 := by norm_num
    · rw [h]; norm_num
  have h_eq4 : (k - (-1) = 0) ↔ (k = -1) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 0 - 1 := by rw [h]
        _ = -1 := by ring
    · rw [h]; ring
  have h_eq5 : (k - (-1) = 2) ↔ (k = 1) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 2 - 1 := by rw [h]
        _ = 1 := by norm_num
    · rw [h]; norm_num
  have h_eq6 : (k - (-1) = -2) ↔ (k = -3) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = -2 - 1 := by rw [h]
        _ = -3 := by norm_num
    · rw [h]; norm_num
  simp only [h_eq1, h_eq2, h_eq3, h_eq4, h_eq5, h_eq6]
  have h31 : (3 : ZMod m) ≠ 1 := by
    simpa using zmod_ne_of_lt (m := m) 3 1 (by omega) (by omega) (by decide)
  have h3n1 : (3 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 3 1 (by omega) (by omega)
  have hn31 : (-3 : ZMod m) ≠ 1 := fun h => h3n1 (neg_eq_iff_eq_neg.mp h)
  have hn3n1 : (-3 : ZMod m) ≠ -1 := fun h => h31 (neg_inj.mp h)
  have h3n3 : (3 : ZMod m) ≠ -3 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 3 3 (by omega) (by omega)
  by_cases hk1 : k = 1
  · subst hk1; simp [h1n, hn31.symm]; ring
  · by_cases hkn1 : k = -1
    · subst hkn1; simp [h1n.symm, h3n1.symm]; ring
    · by_cases hk3 : k = 3
      · subst hk3; simp [h31, h3n1, h3n3]; ring
      · by_cases hkn3 : k = -3
        · subst hkn3; simp [hn31, hn3n1, h3n3.symm]; ring
        · simp [hk1, hkn1, hk3, hkn3]

-- Pure scalar helper bounds for m ≥ 53 (no ZMod in context!)
lemma large_B0_bound {r z : ℝ} (hr2 : r ^ 2 = 3)
    (hr_lo : 173205 / 100000 < r) (hr_hi : r < 173206 / 100000)
    (hz_pos : 0 < z) (hz_le : z ≤ 1 / 53) :
    let a := r + z / 3
    let u1 := (8 * r - 14) - (4 / 5 : ℝ) * z
    let y0 := a + 2 * u1 * z
    |(1 + (-1 - r * z / 6 - z ^ 2 / 54) - phi y0 + (-3 * a * z * u1 ^ 2))| ≤ (39 / 100 : ℝ) * z := by
  intro a u1 y0
  have hid : 1 + (-1 - r * z / 6 - z ^ 2 / 54) - phi y0 + (-3 * a * z * u1 ^ 2) =
      z * ((1933 - 6697 / 6 * r) +
        (-1150637 / 270 + 73709 / 30 * r) * z +
        (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 +
        (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
        (-2656 / 25 + 1536 / 25 * r) * z ^ 4 +
        (-256 / 125) * z ^ 5) := by
    dsimp only [phi, y0, a, u1]
    linear_combination
      ((1 / 2 : ℝ) * r + (1261 / 2 : ℝ) * z + (-168 : ℝ) * r * z + (-1356 : ℝ) * z ^ 2 +
        (384 : ℝ) * r * z ^ 2 + (-53504 / 5 : ℝ) * z ^ 3 + (2048 : ℝ) * r * z ^ 3 +
        (-3072 / 5 : ℝ) * z ^ 4) * hr2
  rw [hid, abs_mul, abs_of_pos hz_pos]
  have hc1 : |1933 - 6697 / 6 * r| ≤ 27 / 100 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |-1150637 / 270 + 73709 / 30 * r| ≤ 61 / 10 := by rw [abs_le]; constructor <;> linarith
  have hc3 : |-11532631 / 270 + 1849376 / 75 * r| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  have hc4 : |-276068 / 75 + 53216 / 25 * r| ≤ 7 := by rw [abs_le]; constructor <;> linarith
  have hc5 : |-2656 / 25 + 1536 / 25 * r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hz2 : z ^ 2 ≤ (1 / 53) ^ 2 := by nlinarith
  have hz3 : z ^ 3 ≤ (1 / 53) ^ 3 := by nlinarith
  have hz4 : z ^ 4 ≤ (1 / 53) ^ 4 := by nlinarith
  have hz5 : z ^ 5 ≤ (1 / 53) ^ 5 := by nlinarith
  have ha1 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
    (-2656 / 25 + 1536 / 25 * r) * z ^ 4) ((-256 / 125) * z ^ 5)
  have ha2 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3)
    ((-2656 / 25 + 1536 / 25 * r) * z ^ 4)
  have ha3 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2) ((-276068 / 75 + 53216 / 25 * r) * z ^ 3)
  have ha4 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z)
    ((-11532631 / 270 + 1849376 / 75 * r) * z ^ 2)
  have ha5 := abs_add_le (1933 - 6697 / 6 * r) ((-1150637 / 270 + 73709 / 30 * r) * z)
  simp only [abs_mul, abs_of_pos hz_pos, abs_of_pos (pow_pos hz_pos _)] at ha1 ha2 ha3 ha4 ha5
  have h256 : |(-256 / 125 : ℝ)| = 256 / 125 := by norm_num
  rw [h256] at ha1
  have ht2 : |-1150637 / 270 + 73709 / 30 * r| * z ≤ (61 / 10 : ℝ) * (1 / 53) :=
    mul_le_mul hc2 hz_le hz_pos.le (by norm_num)
  have ht3 : |-11532631 / 270 + 1849376 / 75 * r| * z ^ 2 ≤ 5 * (1 / 53) ^ 2 :=
    mul_le_mul hc3 hz2 (sq_nonneg _) (by norm_num)
  have ht4 : |-276068 / 75 + 53216 / 25 * r| * z ^ 3 ≤ 7 * (1 / 53) ^ 3 :=
    mul_le_mul hc4 hz3 (pow_nonneg hz_pos.le 3) (by norm_num)
  have ht5 : |-2656 / 25 + 1536 / 25 * r| * z ^ 4 ≤ 1 * (1 / 53) ^ 4 :=
    mul_le_mul hc5 hz4 (pow_nonneg hz_pos.le 4) (by norm_num)
  have hpoly : |(1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
      (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
      (-2656 / 25 + 1536 / 25 * r) * z ^ 4 + (-256 / 125) * z ^ 5| ≤ 39 / 100 := by
    linarith only [ha1, ha2, ha3, ha4, ha5, hc1, ht2, ht3, ht4, ht5, hz5]
  nlinarith only [hpoly, hz_pos]

lemma large_N1_bound {r z : ℝ} (hr2 : r ^ 2 = 3)
    (hr_lo : 173205 / 100000 < r) (hr_hi : r < 173206 / 100000)
    (hz_pos : 0 < z) (hz_le : z ≤ 1 / 53) :
    let a := r + z / 3
    let u1 := (8 * r - 14) - (4 / 5 : ℝ) * z
    let y0 := a + 2 * u1 * z
    |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| ≤ (346 / 1000 : ℝ) * z := by
  intro a u1 y0
  have hid : (3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2) =
      z * ((-9496 / 15 + 5482 / 15 * r) +
        (135847 / 45 - 26272 / 15 * r) * z +
        (13184 / 75 - 512 / 5 * r) * z ^ 2 +
        (128 / 25) * z ^ 3) := by
    dsimp only [y0, a, u1]
    linear_combination ((-9 : ℝ) + (-64 : ℝ) * z + (512 : ℝ) * z ^ 2) * hr2
  rw [hid, abs_mul, abs_of_pos hz_pos]
  have hc1 : |-9496 / 15 + 5482 / 15 * r| ≤ 62 / 1000 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |135847 / 45 - 26272 / 15 * r| ≤ 149 / 10 := by rw [abs_le]; constructor <;> linarith
  have hc3 : |13184 / 75 - 512 / 5 * r| ≤ 17 / 10 := by rw [abs_le]; constructor <;> linarith
  have hz2 : z ^ 2 ≤ (1 / 53) ^ 2 := by nlinarith
  have hz3 : z ^ 3 ≤ (1 / 53) ^ 3 := by nlinarith
  have ha1 := abs_add_le ((-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z +
    (13184 / 75 - 512 / 5 * r) * z ^ 2) ((128 / 25) * z ^ 3)
  have ha2 := abs_add_le ((-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z)
    ((13184 / 75 - 512 / 5 * r) * z ^ 2)
  have ha3 := abs_add_le (-9496 / 15 + 5482 / 15 * r) ((135847 / 45 - 26272 / 15 * r) * z)
  simp only [abs_mul, abs_of_pos hz_pos, abs_of_pos (pow_pos hz_pos _)] at ha1 ha2 ha3
  have h128 : |(128 / 25 : ℝ)| = 128 / 25 := by norm_num
  rw [h128] at ha1
  have ht2 : |135847 / 45 - 26272 / 15 * r| * z ≤ (149 / 10 : ℝ) * (1 / 53) :=
    mul_le_mul hc2 hz_le hz_pos.le (by norm_num)
  have ht3 : |13184 / 75 - 512 / 5 * r| * z ^ 2 ≤ (17 / 10 : ℝ) * (1 / 53) ^ 2 :=
    mul_le_mul hc3 hz2 (sq_nonneg _) (by norm_num)
  have hpoly : |(-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z +
      (13184 / 75 - 512 / 5 * r) * z ^ 2 + (128 / 25) * z ^ 3| ≤ 346 / 1000 := by
    linarith only [ha1, ha2, ha3, hc1, ht2, ht3, hz3]
  nlinarith only [hpoly, hz_pos]

/-- Step-0 residual bound for all m ≥ 53. -/
lemma large_step0_bound {m : ℕ} [NeZero m] (hm : 53 ≤ m) :
    let z : ℝ := 1 / (m : ℝ)
    let a : ℝ := Real.sqrt 3 + z / 3
    let u1 : ℝ := (8 * Real.sqrt 3 - 14) - (4 / 5 : ℝ) * z
    let u₀ : ZMod m → ℝ := oneHarm u1
    l1Norm (Tmap a u₀ - u₀) ≤ (4 / 5 : ℝ) * z := by
  intro z a u1 u₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm53 : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hz_pos : 0 < z := by positivity
  have hz_le : z ≤ 1 / 53 := by
    dsimp only [z]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hm53
  have hm7 : 7 ≤ m := by omega
  set r : ℝ := Real.sqrt 3
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hr_lo, hr_hi⟩ := sqrt3_bounds
  change (173205 / 100000 : ℝ) < r at hr_lo
  change r < (173206 / 100000 : ℝ) at hr_hi
  have ha_hi : a ≤ 173206 / 100000 + z / 3 := by dsimp only [a]; linarith only [hr_hi]
  have ha_pos : 0 < a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have hu1_neg : u1 < 0 := by dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_lo : -(16 / 100 : ℝ) ≤ u1 := by dsimp only [u1]; linarith only [hr_lo, hz_le]
  have hw0 : w0Val u₀ = 2 * u1 := oneHarm_w0 hm7 u1
  have hy0_eq : yVal a u₀ = a + 2 * u1 * z := by
    dsimp only [yVal, z]; rw [hw0]; ring
  set y0 : ℝ := yVal a u₀
  have hy0_lo : (1731 / 1000 : ℝ) ≤ y0 := by
    rw [hy0_eq]; dsimp only [a, u1]; nlinarith only [hr_lo, hr_hi, hz_pos, hz_le]
  have hy0_hi : y0 ≤ 1733 / 1000 := by
    rw [hy0_eq]; dsimp only [a, u1]; nlinarith only [hr_lo, hr_hi, hz_pos, hz_le]
  have hp1_eq : -p1Val a = 3 + r * z + z ^ 2 / 6 := by
    dsimp only [p1Val, a]; linear_combination (3 / 2 : ℝ) * hr2
  have hp1_ge3 : 3 ≤ -p1Val a := by rw [hp1_eq]; nlinarith only [hr_lo, hz_pos]
  have hden0_ge : (260 / 1000 : ℝ) + (173 / 100 : ℝ) * z ≤ denomVal a u₀ := by
    dsimp only [denomVal]
    change (260 / 1000 : ℝ) + (173 / 100 : ℝ) * z ≤ -p1Val a + (y0 + 2) * (1 - y0)
    rw [hp1_eq]
    nlinarith only [hr_lo, hz_pos, hy0_lo, hy0_hi]
  have hden0_pos : 0 < denomVal a u₀ := by linarith only [hden0_ge, hz_pos]
  have hR_eval : ∀ k : ZMod m, Rvec a u₀ k =
      (if k = 0 then (p2Val a * z) * (2 * u1 ^ 2)
       else if k = 2 ∨ k = -2 then (p2Val a * z) * u1 ^ 2
       else 0) +
      (if k = 1 ∨ k = -1 then ((-1 / 2 : ℝ) * z ^ 2) * (3 * u1 ^ 3)
       else if k = 3 ∨ k = -3 then ((-1 / 2 : ℝ) * z ^ 2) * u1 ^ 3
       else 0) := by
    intro k
    unfold Rvec
    rw [oneHarm_conv_sq hm7 u1 k, oneHarm_conv_cube hm7 u1 k]
    have hz1 : p2Val a / (m : ℝ) = p2Val a * z := by dsimp only [z]; ring
    have hz2 : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = (-1 / 2 : ℝ) * z ^ 2 := by dsimp only [z]; ring
    rw [hz1, hz2]
    congr 1 <;> split_ifs <;> ring
  have h10 : (1 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 1 0 (by omega) (by omega) (by decide)
  have h20 : (2 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 2 0 (by omega) (by omega) (by decide)
  have h30 : (3 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 3 0 (by omega) (by omega) (by decide)
  have h1n1 : (1 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  have h1n2 : (1 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 1 2 (by omega) (by omega)
  have h21 : (2 : ZMod m) ≠ 1 := by simpa using zmod_ne_of_lt (m := m) 2 1 (by omega) (by omega) (by decide)
  have h2n1 : (2 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 1 (by omega) (by omega)
  have h2n2 : (2 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
  have h2n3 : (2 : ZMod m) ≠ -3 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 3 (by omega) (by omega)
  have h31 : (3 : ZMod m) ≠ 1 := by simpa using zmod_ne_of_lt (m := m) 3 1 (by omega) (by omega) (by decide)
  have h3n1 : (3 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 1 (by omega) (by omega)
  have h32 : (3 : ZMod m) ≠ 2 := by simpa using zmod_ne_of_lt (m := m) 3 2 (by omega) (by omega) (by decide)
  have h3n2 : (3 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 2 (by omega) (by omega)
  have h3n3 : (3 : ZMod m) ≠ -3 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 3 (by omega) (by omega)
  have hn10 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h10
  have hn20 : (-2 : ZMod m) ≠ 0 := neg_ne_zero.mpr h20
  have hn30 : (-3 : ZMod m) ≠ 0 := neg_ne_zero.mpr h30
  have hR0 : Rvec a u₀ 0 = -3 * a * z * u1 ^ 2 := by
    rw [hR_eval 0]
    simp only [↓reduceIte, h10.symm, hn10.symm, h30.symm, hn30.symm, or_self, add_zero, p2Val]
    ring
  have hR1 : Rvec a u₀ 1 = (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 3 := by
    rw [hR_eval 1]
    simp only [h10, h21.symm, h1n2, or_self, ↓reduceIte, true_or, zero_add]
    ring
  have hR2 : Rvec a u₀ 2 = (-3 * a / 2) * z * u1 ^ 2 := by
    rw [hR_eval 2]
    simp only [h20, true_or, ↓reduceIte, h21, h2n1, h32.symm, h2n3, or_self, add_zero, p2Val]
  have hR3 : Rvec a u₀ 3 = (-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3 := by
    rw [hR_eval 3]
    simp only [h30, h32, h3n2, h31, h3n1, true_or, ↓reduceIte, or_self, zero_add]
  have hsupp : ∀ k : ZMod m, k ∉ ({0, 1, -1, 2, -2, 3, -3} : Finset (ZMod m)) →
      Tmap a u₀ k - u₀ k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hk0, hk1, hkn1, hk2, hkn2, hk3, hkn3⟩
    have hR : Rvec a u₀ k = 0 := by
      rw [hR_eval k]; simp [hk0, hk1, hkn1, hk2, hkn2, hk3, hkn3]
    have hu : u₀ k = 0 := by simp [u₀, oneHarm, hk1, hkn1]
    simp [Tmap, hk0, hk1, hkn1, hu, hR]
  have hl1_eq : l1Norm (Tmap a u₀ - u₀) =
      |Tmap a u₀ 0 - u₀ 0| + 2 * |Tmap a u₀ 1 - u₀ 1| +
      2 * |Tmap a u₀ 2 - u₀ 2| + 2 * |Tmap a u₀ 3 - u₀ 3| := by
    unfold l1Norm
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, -1, 2, -2, 3, -3} : Finset (ZMod m)))
      (fun k _ hk => by simp [Pi.sub_apply, hsupp k hk])]
    have hev : ∀ k : ZMod m, |Tmap a u₀ (-k) - u₀ (-k)| = |Tmap a u₀ k - u₀ k| := by
      intro k
      have hu : u₀ (-k) = u₀ k := oneHarm_even u1 k
      have hT : Tmap a u₀ (-k) = Tmap a u₀ k := by
        unfold Tmap
        by_cases hk0 : k = 0
        · simp only [hk0, neg_zero, ↓reduceIte]
        · have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
          have h1 := neg_mem_pair_iff (1 : ZMod m) k
          by_cases hk1 : k = 1 ∨ k = -1
          · simp only [hk0, hnk0, hk1, h1.mpr hk1, ↓reduceIte]
          · have hnk1 : ¬(-k = 1 ∨ -k = -1) := fun h => hk1 (h1.mp h)
            have hRk : Rvec a u₀ (-k) = Rvec a u₀ k := by
              rw [hR_eval (-k), hR_eval k]
              simp only [hk0, hnk0, hk1, hnk1, neg_mem_pair_iff, ↓reduceIte]
            simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte, hu, hRk]
      rw [hu, hT]
    have hn21 : (-2 : ZMod m) ≠ 1 := fun h => h2n1 (neg_eq_iff_eq_neg.mp h)
    have hn2n1 : (-2 : ZMod m) ≠ -1 := fun h => h21 (neg_inj.mp h)
    have hn31 : (-3 : ZMod m) ≠ 1 := fun h => h3n1 (neg_eq_iff_eq_neg.mp h)
    have hn3n1 : (-3 : ZMod m) ≠ -1 := fun h => h31 (neg_inj.mp h)
    have hn32 : (-3 : ZMod m) ≠ 2 := fun h => h3n2 (neg_eq_iff_eq_neg.mp h)
    have hn3n2 : (-3 : ZMod m) ≠ -2 := fun h => h32 (neg_inj.mp h)
    rw [Finset.sum_insert (by simp [h10.symm, hn10.symm, h20.symm, hn20.symm, h30.symm, hn30.symm])]
    rw [Finset.sum_insert (by simp [h1n1, h21.symm, hn21.symm, h31.symm, hn31.symm])]
    rw [Finset.sum_insert (by simp [h2n1.symm, hn2n1.symm, h3n1.symm, hn3n1.symm])]
    rw [Finset.sum_insert (by simp [h2n2, h32.symm, hn32.symm])]
    rw [Finset.sum_insert (by simp [h3n2.symm, hn3n2.symm])]
    rw [Finset.sum_insert (by simp [h3n3])]
    rw [Finset.sum_singleton]
    simp only [Pi.sub_apply]
    rw [hev 1, hev 2, hev 3]
    ring
  have hd0 : |Tmap a u₀ 0 - u₀ 0| ≤ (13 / 100 : ℝ) * z := by
    have hu0 : u₀ 0 = 0 := by simp [u₀, oneHarm, h10.symm, hn10.symm]
    have hT0 : Tmap a u₀ 0 - u₀ 0 = -(1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0) / p1Val a := by
      simp [Tmap, hu0, y0]
    rw [hT0, abs_div, abs_neg, abs_of_neg (by linarith only [hp1_ge3] : p1Val a < 0)]
    have hmz : (m : ℝ) * phi a = -1 - r * z / 6 - z ^ 2 / 54 := by
      have hm_inv : (m : ℝ) * z = 1 := by dsimp only [z]; field_simp [hm_pos.ne']
      have h1 : phi a = z * (-1 - r * z / 6 - z ^ 2 / 54) := by
        dsimp only [phi, a]; linear_combination (-(r / 2) - z / 2) * hr2
      rw [h1, ← mul_assoc, hm_inv, one_mul]
    have hB0_abs : |1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0| ≤ (39 / 100 : ℝ) * z := by
      rw [hmz, hR0, hy0_eq]
      exact large_B0_bound hr2 hr_lo hr_hi hz_pos hz_le
    calc |1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0| / (-p1Val a)
        ≤ ((39 / 100 : ℝ) * z) / (-p1Val a) := div_le_div_of_nonneg_right hB0_abs (by linarith only [hp1_ge3])
      _ ≤ ((39 / 100 : ℝ) * z) / 3 :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hz_pos.le) (by norm_num) hp1_ge3
      _ = (13 / 100 : ℝ) * z := by ring
  have hd1 : 2 * |Tmap a u₀ 1 - u₀ 1| ≤ (19 / 100 : ℝ) * z := by
    have hu1_eq : u₀ 1 = u1 := by simp [u₀, oneHarm]
    have hT1 : Tmap a u₀ 1 - u₀ 1 =
        ((3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1) + Rvec a u₀ 1 / (sVal a u₀ * u1) := by
      simp only [Tmap, h10, ↓reduceIte, true_or, hu1_eq, y0]; ring
    rw [hT1]
    have htri := abs_add_le ((3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1)
      (Rvec a u₀ 1 / (sVal a u₀ * u1))
    have hy02_pos : 0 < y0 + 2 := by linarith only [hy0_lo]
    have hlead_abs : |(3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1| ≤ (93 / 1000 : ℝ) * z := by
      have hfac : (3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1 =
          ((3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)) / (y0 + 2) := by
        field_simp [hy02_pos.ne']; ring
      rw [hfac, abs_div, abs_of_pos hy02_pos]
      have hN1 : |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| ≤ (346 / 1000 : ℝ) * z := by
        rw [hy0_eq]; exact large_N1_bound hr2 hr_lo hr_hi hz_pos hz_le
      calc |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| / (y0 + 2)
          ≤ ((346 / 1000 : ℝ) * z) / (y0 + 2) := div_le_div_of_nonneg_right hN1 hy02_pos.le
        _ ≤ ((346 / 1000 : ℝ) * z) / (3731 / 1000) :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hz_pos.le) (by norm_num) (by linarith only [hy0_lo])
        _ ≤ (93 / 1000 : ℝ) * z := by nlinarith only [hz_pos]
    have hR1_abs : |Rvec a u₀ 1 / (sVal a u₀ * u1)| ≤ (2 / 1000 : ℝ) * z := by
      rw [hR1]
      have hs0_ge : (186 / 100 : ℝ) ≤ sVal a u₀ := by
        dsimp only [sVal]; change (186 / 100 : ℝ) ≤ (y0 + 2) / 2; linarith only [hy0_lo]
      have hs0_pos : 0 < sVal a u₀ := by linarith only [hs0_ge]
      have hcancel : (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 3 / (sVal a u₀ * u1) =
          (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 / sVal a u₀ := by
        field_simp [hs0_pos.ne', hu1_neg.ne]
      rw [hcancel, abs_div, abs_of_pos hs0_pos]
      have hnum : |(-3 / 2 : ℝ) * z ^ 2 * u1 ^ 2| = (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_nonneg (sq_nonneg u1)]
        norm_num
      rw [hnum]
      have hle1 : (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 ≤ (3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2 := by
        have h1 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
        have h2 : u1 ^ 2 ≤ (16 / 100) ^ 2 := by nlinarith only [hu1_neg, hu1_lo]
        nlinarith only [h1, h2, hz_pos]
      calc (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 / sVal a u₀
          ≤ ((3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2) / sVal a u₀ :=
            div_le_div_of_nonneg_right hle1 hs0_pos.le
        _ ≤ ((3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2) / (186 / 100) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hz_pos])) (by norm_num))
              (by norm_num) hs0_ge
        _ ≤ (2 / 1000 : ℝ) * z := by nlinarith only [hz_pos]
    linarith only [htri, hlead_abs, hR1_abs]
  have hd2 : 2 * |Tmap a u₀ 2 - u₀ 2| ≤ (47 / 100 : ℝ) * z := by
    have hu2 : u₀ 2 = 0 := by simp [u₀, oneHarm, h21, h2n1]
    have hT2 : Tmap a u₀ 2 - u₀ 2 = Rvec a u₀ 2 / denomVal a u₀ := by
      simp [Tmap, h20, h21, h2n1, hu2]
    rw [hT2, hR2, abs_div, abs_of_pos hden0_pos]
    have hnum : |(-3 * a / 2) * z * u1 ^ 2| = (3 * a / 2) * z * u1 ^ 2 := by
      have : (-3 * a / 2) * z * u1 ^ 2 = -((3 * a / 2) * z * u1 ^ 2) := by ring
      rw [this, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha_pos]) hz_pos.le) (sq_nonneg _))]
    rw [hnum]
    have hmul : 2 * ((3 * a / 2) * z * u1 ^ 2 / denomVal a u₀) =
        (3 * a * u1 ^ 2 / denomVal a u₀) * z := by ring
    rw [hmul]
    have hfrac : 3 * a * u1 ^ 2 / denomVal a u₀ ≤ 47 / 100 := by
      rw [div_le_iff₀ hden0_pos]
      have hu1_sq : u1 ^ 2 ≤ (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 := by
        have hneg : -u1 ≤ 1436 / 10000 + (4 / 5 : ℝ) * z := by dsimp only [u1]; linarith only [hr_lo]
        nlinarith only [hu1_neg, hneg]
      have h3a : 3 * a * u1 ^ 2 ≤ 3 * (173206 / 100000 + z / 3) * (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hu1_sq (by linarith only [ha_pos] : 0 ≤ 3 * a)
        have h2 := mul_le_mul_of_nonneg_right (by linarith only [ha_hi] : 3 * a ≤ 3 * (173206 / 100000 + z / 3))
          (sq_nonneg (1436 / 10000 + (4 / 5 : ℝ) * z))
        linarith only [h1, h2]
      have hpoly : 3 * (173206 / 100000 + z / 3) * (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 ≤
          (47 / 100 : ℝ) * (260 / 1000 + (173 / 100 : ℝ) * z) := by
        nlinarith only [hz_pos, hz_le, sq_nonneg z]
      linarith only [h3a, hpoly, hden0_ge]
    nlinarith only [hfrac, hz_pos]
  have hd3 : 2 * |Tmap a u₀ 3 - u₀ 3| ≤ (5 / 1000 : ℝ) * z := by
    have hu3 : u₀ 3 = 0 := by simp [u₀, oneHarm, h31, h3n1]
    have hT3 : Tmap a u₀ 3 - u₀ 3 = Rvec a u₀ 3 / denomVal a u₀ := by
      simp [Tmap, h30, h31, h3n1, hu3]
    rw [hT3, hR3, abs_div, abs_of_pos hden0_pos]
    have hnum : |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| ≤ (1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z), abs_pow]
      have h12 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h12]
      have habsu : |u1| ≤ 16 / 100 := by rw [abs_of_neg hu1_neg]; linarith only [hu1_lo]
      have hu3' : |u1| ^ 3 ≤ (16 / 100) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habsu 3
      have hz2' : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      nlinarith only [hu3', hz2', hz_pos]
    have hden_ge : (26 / 100 : ℝ) ≤ denomVal a u₀ := by linarith only [hden0_ge, hz_pos]
    have hdiv : |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| / denomVal a u₀ ≤
        ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / (26 / 100) := by
      calc |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| / denomVal a u₀
          ≤ ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / denomVal a u₀ :=
            div_le_div_of_nonneg_right hnum hden0_pos.le
        _ ≤ ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / (26 / 100) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hz_pos])) (by norm_num))
              (by norm_num) hden_ge
    linarith only [hdiv, hz_pos]
  rw [hl1_eq]
  linarith only [hd0, hd1, hd2, hd3, hz_pos]

/-- Uniform Fourier construction for m = n + 1 ≥ 53. -/
theorem large_order {n : ℕ} (hn : 52 ≤ n) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  let m : ℕ := n + 1
  have hm53 : 53 ≤ m := by omega
  have hm7 : 7 ≤ m := by omega
  have : NeZero m := ⟨Nat.succ_ne_zero n⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm53R : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm53
  let z : ℝ := 1 / (m : ℝ)
  have hz_pos : 0 < z := by positivity
  have hz_le : z ≤ 1 / 53 := by
    dsimp only [z]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hm53R
  let a : ℝ := Real.sqrt 3 + z / 3
  let u1 : ℝ := (8 * Real.sqrt 3 - 14) - (4 / 5 : ℝ) * z
  let u₀ : ZMod m → ℝ := oneHarm u1
  let ρ : ℝ := (8 / 5 : ℝ) * z
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨hr_lo, hr_hi⟩ := sqrt3_bounds
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_ge1 : 1 ≤ a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have ha_lo : (173205 / 100000 : ℝ) ≤ a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have ha_hi : a ≤ 174 / 100 := by dsimp only [a]; linarith only [hr_hi, hz_le]
  have hu1_neg : u1 < 0 := by dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_abs_lo : (1435 / 10000 : ℝ) ≤ |u1| := by
    rw [abs_of_neg hu1_neg]; dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_abs_hi : |u1| ≤ 16 / 100 := by
    rw [abs_of_neg hu1_neg]; dsimp only [u1]; linarith only [hr_lo, hz_le]
  have hu₀_even : ∀ k, u₀ (-k) = u₀ k := oneHarm_even u1
  have hu₀_1 : u₀ 1 = u1 := by simp [u₀, oneHarm]
  have hu₀_norm : l1Norm u₀ = 2 * |u1| := oneHarm_l1Norm hm7 u1
  have hu₀_w0 : w0Val u₀ = 2 * u1 := oneHarm_w0 hm7 u1
  have hp1_eq : -p1Val a = 3 + Real.sqrt 3 * z + z ^ 2 / 6 := by
    dsimp only [p1Val, a]; linear_combination (3 / 2 : ℝ) * hr2
  have hp1_ge3 : 3 ≤ -p1Val a := by rw [hp1_eq]; nlinarith only [hr_lo, hz_pos]
  -- Bounds on yVal a u in B_1(u₀, ρ)
  have hy_lo_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → (1731 / 1000 : ℝ) ≤ yVal a u := by
    intro u _ hball
    have hdiff : |w0Val u - w0Val u₀| ≤ ρ := by
      have hsub : w0Val u - w0Val u₀ = ∑ k : ZMod m, (u - u₀) k := by
        unfold w0Val; rw [← Finset.sum_sub_distrib]; rfl
      rw [hsub]; exact (abs_sum_le_l1Norm (u - u₀)).trans hball
    have hw_lo : 2 * u1 - ρ ≤ w0Val u := by rw [← hu₀_w0]; linarith only [(abs_le.mp hdiff).1]
    have hy_ge : a + (2 * u1 - ρ) * z ≤ yVal a u := by
      dsimp only [yVal, z]
      have : (2 * u1 - ρ) / (m : ℝ) ≤ w0Val u / (m : ℝ) :=
        div_le_div_of_nonneg_right hw_lo hm_pos.le
      linarith only [this, show (2 * u1 - ρ) * (1 / (m : ℝ)) = (2 * u1 - ρ) / (m : ℝ) by ring]
    dsimp only [a, u1, ρ] at hy_ge
    nlinarith only [hy_ge, hr_lo, hr_hi, hz_pos, hz_le]
  have hy_hi_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → yVal a u ≤ 1734 / 1000 := by
    intro u _ hball
    have hdiff : |w0Val u - w0Val u₀| ≤ ρ := by
      have hsub : w0Val u - w0Val u₀ = ∑ k : ZMod m, (u - u₀) k := by
        unfold w0Val; rw [← Finset.sum_sub_distrib]; rfl
      rw [hsub]; exact (abs_sum_le_l1Norm (u - u₀)).trans hball
    have hw_hi : w0Val u ≤ 2 * u1 + ρ := by rw [← hu₀_w0]; linarith only [(abs_le.mp hdiff).2]
    have hy_le : yVal a u ≤ a + (2 * u1 + ρ) * z := by
      dsimp only [yVal, z]
      have : w0Val u / (m : ℝ) ≤ (2 * u1 + ρ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hw_hi hm_pos.le
      linarith only [this, show (2 * u1 + ρ) * (1 / (m : ℝ)) = (2 * u1 + ρ) / (m : ℝ) by ring]
    dsimp only [a, u1, ρ] at hy_le
    nlinarith only [hy_le, hr_lo, hr_hi, hz_pos, hz_le]
  -- Bound on 2 * |Rvec a v 1| in B_1(u₀, ρ)
  have hR1_bd : ∀ v, (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ →
      2 * |Rvec a v 1| ≤ (29 / 10 : ℝ) * z ^ 2 := by
    intro v hv_ev hv_ball
    have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm7
    have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm7
    have h12 : (1 : ZMod m) ≠ 2 := by
      simpa using zmod_ne_of_lt (m := m) 1 2 (by omega) (by omega) (by decide)
    have h1n2 : (1 : ZMod m) ≠ -2 := by
      simpa using zmod_ne_neg_of_add_lt (m := m) 1 2 (by omega) (by omega)
    have hcu₀ : conv u₀ u₀ 1 = 0 := by
      rw [oneHarm_conv_sq hm7 u1 1]
      simp only [h10, h12, h1n2, or_self, ↓reduceIte]
    have hv_norm : l1Norm v ≤ 36 / 100 := by
      have h1 : l1Norm v ≤ l1Norm (v - u₀) + l1Norm u₀ := by
        simpa using l1Norm_add_le (v - u₀) u₀
      rw [hu₀_norm] at h1
      dsimp only [ρ] at hv_ball
      linarith only [h1, hv_ball, hu1_abs_hi, hz_le]
    have hcvv1 : 2 * |conv v v 1| ≤ (1088 / 1000 : ℝ) * z := by
      have heq : conv v v 1 = (conv v v - conv u₀ u₀) 1 := by simp [hcu₀]
      rw [heq]
      have hev_diff : ∀ k, (conv v v - conv u₀ u₀) (-k) = (conv v v - conv u₀ u₀) k := fun k => by
        simp only [Pi.sub_apply, conv_even hv_ev hv_ev k, conv_even hu₀_even hu₀_even k]
      have hpair := pair_abs_le_l1Norm hev_diff 1 h1n
      have hlip := l1Norm_conv_sq_sub_le v u₀
      have hsum_le : l1Norm v + l1Norm u₀ ≤ 68 / 100 := by
        rw [hu₀_norm]; linarith only [hv_norm, hu1_abs_hi]
      have hmul : (l1Norm v + l1Norm u₀) * l1Norm (v - u₀) ≤ (68 / 100 : ℝ) * ρ :=
        mul_le_mul hsum_le hv_ball (l1Norm_nonneg _) (by norm_num)
      dsimp only [ρ] at hmul
      linarith only [hpair, hlip, hmul]
    have hcvvv1 : 2 * |conv (conv v v) v 1| ≤ (36 / 100 : ℝ) ^ 3 := by
      have hev3 : ∀ k, conv (conv v v) v (-k) = conv (conv v v) v k :=
        conv_even (conv_even hv_ev hv_ev) hv_ev
      have hpair := pair_abs_le_l1Norm hev3 1 h1n
      have h2 : l1Norm (conv v v) ≤ (36 / 100 : ℝ) ^ 2 := by
        calc l1Norm (conv v v) ≤ l1Norm v * l1Norm v := l1Norm_conv_le v v
          _ ≤ (36 / 100) * (36 / 100) := mul_le_mul hv_norm hv_norm (l1Norm_nonneg v) (by norm_num)
          _ = (36 / 100) ^ 2 := by ring
      have h3 : l1Norm (conv (conv v v) v) ≤ (36 / 100 : ℝ) ^ 3 := by
        calc l1Norm (conv (conv v v) v) ≤ l1Norm (conv v v) * l1Norm v := l1Norm_conv_le _ _
          _ ≤ (36 / 100) ^ 2 * (36 / 100) := mul_le_mul h2 hv_norm (l1Norm_nonneg v) (by norm_num)
          _ = (36 / 100) ^ 3 := by ring
      linarith only [hpair, h3]
    have hR_tri : 2 * |Rvec a v 1| ≤
        (3 * a / 2) * z * (2 * |conv v v 1|) + (1 / 2 : ℝ) * z ^ 2 * (2 * |conv (conv v v) v 1|) := by
      unfold Rvec p2Val
      have h1 := abs_add_le ((-3 * a / 2 / (m : ℝ)) * conv v v 1)
        (((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v 1)
      rw [abs_mul, abs_mul] at h1
      have ha1 : |-3 * a / 2 / (m : ℝ)| = (3 * a / 2) * z := by
        have : -3 * a / 2 / (m : ℝ) = -((3 * a / 2) * z) := by dsimp only [z]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      have ha2 : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = (1 / 2 : ℝ) * z ^ 2 := by
        have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -((1 / 2 : ℝ) * z ^ 2) := by dsimp only [z]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      rw [ha1, ha2] at h1
      linarith only [h1]
    have ht1 : (3 * a / 2) * z * (2 * |conv v v 1|) ≤ (3 * (174 / 100) / 2) * z * ((1088 / 1000 : ℝ) * z) := by
      have hc : (3 * a / 2) * z ≤ (3 * (174 / 100) / 2) * z := by nlinarith only [ha_hi, hz_pos]
      exact mul_le_mul hc hcvv1 (by positivity) (by positivity)
    have ht2 : (1 / 2 : ℝ) * z ^ 2 * (2 * |conv (conv v v) v 1|) ≤ (1 / 2 : ℝ) * z ^ 2 * (36 / 100 : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hcvvv1 (by positivity)
    nlinarith only [hR_tri, ht1, ht2, sq_nonneg z]
  -- Apply Tmap_lipschitz_on_ball with L = 1 / 2
  have htail_u₀ : ∀ k ∈ tailSet m, u₀ k = 0 := by
    intro k hk
    have hm' := (Finset.mem_filter.mp hk).2
    simp [u₀, oneHarm, hm'.2.1, hm'.2.2]
  have htail_sum : ∑ k ∈ tailSet m, |u₀ k| = 0 :=
    Finset.sum_eq_zero (fun k hk => by rw [htail_u₀ k hk, abs_zero])
  -- At a nonzero self-inverse frequency the seed's quadratic convolution
  -- vanishes. The small spectral box at this frequency is invariant.
  have hself₀ : ModeBound ρ u₀ := by
    intro k _ hk
    have hn (j : ZMod m) (hj : j ≠ -j) : k ≠ j := fun he => hj (he ▸ hk)
    have h1 := zmod_one_ne_neg_one hm7
    have hneg : (-1 : ZMod m) ≠ -(-1) := by simpa using Ne.symm h1
    simp [u₀, oneHarm, hn 1 h1, hn (-1) hneg]
    positivity
  have hselfMap : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u-u₀) ≤ ρ →
      ModeBound ρ u → ModeBound ρ (Tmap a u) := by
    intro u hu hball hself k hk hkneg
    have hn (j : ZMod m) (hj : j ≠ -j) : k ≠ j := fun he => hj (he ▸ hkneg)
    have h1 := zmod_one_ne_neg_one hm7
    have h2 : (2 : ZMod m) ≠ -2 :=
      zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
    have hn1 : (-1 : ZMod m) ≠ -(-1) := by simpa using Ne.symm h1
    have hn2 : (-2 : ZMod m) ≠ -(-2) := by simpa using Ne.symm h2
    have hseed : conv u₀ u₀ k = 0 := by
      rw [show u₀ = oneHarm u1 by rfl, oneHarm_conv_sq hm7]
      simp [hk, hn 2 h2, hn (-2) hn2]
    have huNorm : l1Norm u ≤ 36/100 := by
      have h := l1Norm_add_le (u-u₀) u₀
      rw [sub_add_cancel, hu₀_norm] at h
      dsimp only [ρ] at hball
      linarith only [h,hball,hu1_abs_hi,hz_le]
    have hsq : |conv u u k| ≤ (11/10 : ℝ)*z := by
      have h₁ : |conv u u k| ≤ l1Norm (conv u u - conv u₀ u₀) := by
        simpa [hseed] using (abs_le_l1Norm (conv u u - conv u₀ u₀) k)
      have h₂ := l1Norm_conv_sq_sub_le u u₀
      have h₃ : (l1Norm u + l1Norm u₀) * l1Norm (u-u₀) ≤ (68/100 : ℝ)*ρ := by
        apply mul_le_mul _ hball (l1Norm_nonneg _) (by norm_num)
        rw [hu₀_norm]
        linarith only [huNorm,hu1_abs_hi]
      dsimp only [ρ] at h₃
      linarith only [h₁,h₂,h₃,hz_pos]
    have hcu : |conv (conv u u) u k| ≤ 1/10 := by
      have h₁ := abs_le_l1Norm (conv (conv u u) u) k
      have h₂ := l1Norm_conv_le (conv u u) u
      have h₃ : l1Norm (conv u u) ≤ (36/100 : ℝ)^2 := by
        rw [pow_two]
        exact (l1Norm_conv_le u u).trans (mul_self_le_mul_self (l1Norm_nonneg _) huNorm)
      have h₄ := mul_le_mul h₃ huNorm (l1Norm_nonneg u) (by positivity)
      linarith only [h₁,h₂,h₄]
    have ha : 0 ≤ a := by linarith only [ha_ge1]
    have hR : |Rvec a u k| ≤ 3*z^2 := by
      have hq : p2Val a / (m : ℝ) = -(3*a/2*z) := by dsimp [p2Val,z]; ring
      have hc : (-1/2 : ℝ) / ((m : ℝ)^2) = -(z^2/2) := by dsimp [z]; ring
      unfold Rvec
      rw [hq,hc]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_neg,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 3*a/2*z),
        abs_of_nonneg (by positivity : 0 ≤ z^2/2)]
      have h₁ := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3*a/2*z)
      have h₂ := mul_le_mul_of_nonneg_left hcu (by positivity : 0 ≤ z^2/2)
      have h₃ := mul_nonneg (sub_nonneg.mpr ha_hi) (sq_nonneg z)
      nlinarith only [h₁,h₂,h₃,sq_nonneg z]
    have hy₁ := hy_lo_bd u hu hball
    have hy₂ := hy_hi_bd u hu hball
    have hs₁ : 0 ≤ sVal a u := by unfold sVal; linarith
    have hs₂ : sVal a u ≤ 2 := by unfold sVal; linarith
    have hd : (1/4 : ℝ) ≤ denomVal a u := by
      unfold denomVal
      have h := mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ yVal a u + 1734/1000 + 1 by linarith)
      nlinarith only [hp1_ge3,h]
    have hmode : |u k| ≤ (4/5)*z := by
      have h := hself k hk hkneg
      dsimp only [ρ] at h
      linarith only [h]
    have hsq' : (u k)^2 ≤ ((4/5)*z)^2 := by
      rw [← sq_abs (u k)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmode 2
    have hnum : |-sVal a u * (u k)^2 + Rvec a u k| ≤ 5*z^2 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_neg,abs_of_nonneg hs₁,abs_of_nonneg (sq_nonneg (u k))]
      have h := mul_le_mul hs₂ hsq' (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      nlinarith only [h,hR,sq_nonneg z]
    rw [Tmap, if_neg hk, if_neg (not_or.mpr ⟨hn 1 h1, hn (-1) hn1⟩), abs_div,
      abs_of_pos (show 0 < denomVal a u by linarith only [hd])]
    have h := div_le_div_of_nonneg_left (show 0 ≤ 5*z^2 by positivity) (by norm_num) hd
    have hz2 : z^2 ≤ z/53 := by nlinarith only [hz_pos,hz_le]
    dsimp only [ρ]
    linarith only [div_le_div_of_nonneg_right hnum (by linarith only [hd]),h,hz2,hz_pos]
  have hlip : ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → ModeBound ρ u →
                     (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → ModeBound ρ v →
                     l1Norm (Tmap a u - Tmap a v) ≤ (1 / 2 : ℝ) * l1Norm (u - v) := by
    refine Tmap_lipschitz_on_ball hm7 a ha_ge1 u₀ hu₀_even ρ hρ_pos
      (1731 / 1000) (1734 / 1000) (36 / 100) (128 / 1000) (18 / 100) (259 / 1000)
      ((4 / 5 : ℝ) * z) ((32 / 25 : ℝ) * z ^ 2) ((34 / 100 : ℝ) * z) ((29 / 10 : ℝ) * z ^ 2)
      (1 / 2)
      (by norm_num) (by norm_num) hy_lo_bd hy_hi_bd
      ?_ (by norm_num) ?_ ?_ (by norm_num) ?_ (by positivity) ?_ ?_ ?_ hR1_bd hp1_ge3 ?_
    · rw [hu₀_norm]; dsimp only [ρ]; linarith only [hu1_abs_hi, hz_le]
    · rw [hu₀_1]; dsimp only [ρ]; linarith only [hu1_abs_lo, hz_le]
    · rw [hu₀_1]; dsimp only [ρ]; linarith only [hu1_abs_hi, hz_le]
    · linarith only [hp1_ge3]
    · intro k hk; rw [htail_u₀ k hk, abs_zero, zero_add]; dsimp only [ρ]; linarith
    · rw [htail_sum, zero_add]; dsimp only [ρ]; ring_nf; rfl
    · have h1 : (3 * a / (2 * (m : ℝ))) * (36 / 100 : ℝ) ^ 2 = (3 * a / 2) * (36 / 100 : ℝ) ^ 2 * z := by
        dsimp only [z]; ring
      have h2 : (1 / (2 * (m : ℝ) ^ 2)) * (36 / 100 : ℝ) ^ 3 = (1 / 2 : ℝ) * (36 / 100 : ℝ) ^ 3 * z ^ 2 := by
        dsimp only [z]; ring
      rw [h1, h2]
      have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      nlinarith only [ha_hi, hz_pos, hz2]
    · -- Verify the scalar contraction inequality L_comm + max L_D1 L_D2 ≤ 1/2!
      dsimp only
      have hm_z : (1 : ℝ) / (m : ℝ) = z := rfl
      have h_ls : (1 : ℝ) / (2 * (m : ℝ)) = z / 2 := by dsimp only [z]; ring
      have h_lden : (1 + 2 * (1734 / 1000 : ℝ)) / (m : ℝ) = (4468 / 1000 : ℝ) * z := by
        dsimp only [z]; ring
      have h_lg0 : (3 * (1734 / 1000 : ℝ) ^ 2 - 3) / 2 / (m : ℝ) = (3010134 / 1000000 : ℝ) * z := by
        dsimp only [z]; ring
      have h_l1 : ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) / (m : ℝ) ≤ (244 / 100 : ℝ) * z := by
        have h3a : 3 * a ^ 2 - 3 ≤ 3 * (174 / 100 : ℝ) ^ 2 - 3 := by nlinarith only [ha_lo, ha_hi]
        have hfrac : (3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2 ≤ 244 / 100 := by
          have := div_le_div_of_nonneg_right h3a (by norm_num : (0 : ℝ) ≤ (1731 / 1000 + 2 : ℝ) ^ 2)
          linarith only [this]
        have hrew : ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) / (m : ℝ) =
            ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) * z := by dsimp only [z]; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hfrac hz_pos.le
      have h_lr : (3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
          (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2) ≤ (190 / 100 : ℝ) * z := by
        have hrew : (3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
            (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2) =
            (3 * (36 / 100 : ℝ) * a) * z + (3 * (36 / 100 : ℝ) ^ 2 / 2) * z ^ 2 := by
          dsimp only [z]; ring
        rw [hrew]
        have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
        nlinarith only [ha_hi, hz_pos, hz2]
      have h_lg0_div : (3 * (1734 / 1000 : ℝ) ^ 2 - 3) / 2 / (m : ℝ) / (-p1Val a) ≤ (101 / 100 : ℝ) * z := by
        rw [h_lg0]
        calc (3010134 / 1000000 : ℝ) * z / (-p1Val a)
            ≤ ((3010134 / 1000000 : ℝ) * z) / 3 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hp1_ge3
          _ ≤ (101 / 100 : ℝ) * z := by linarith only [hz_pos]
      have h_rw : max ((1 : ℝ) / 3) (max (1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
          (1 / (259 / 1000))) = 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by
        have h1 : (1 : ℝ) / (259 / 1000) ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by norm_num
        have h2 : (1 : ℝ) / 3 ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by norm_num
        rw [max_eq_left h1, max_eq_right h2]
      have h_rw_lr : max ((1 : ℝ) / 3) (max (1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
          (1 / (259 / 1000))) * ((3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
          (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2)) ≤ (796 / 100 : ℝ) * z := by
        rw [h_rw]
        have hmul := mul_le_mul_of_nonneg_left h_lr (by norm_num : (0 : ℝ) ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
        linarith only [hmul, hz_pos]
      rw [h_ls, h_lden]
      have h_max_D : max ((29 / 10 : ℝ) * z ^ 2 * ((1734 / 1000 + 2) / 2 / 2) /
            ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2)
          ((1734 / 1000 + 2) / 2 * (2 * ((4 / 5 : ℝ) * z)) / (259 / 1000)) ≤ (116 / 10 : ℝ) * z := by
        apply max_le
        · have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
          have hrew : (29 / 10 : ℝ) * z ^ 2 * ((1734 / 1000 + 2) / 2 / 2) /
              ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 =
              ((29 / 10 : ℝ) * ((1734 / 1000 + 2) / 2 / 2) /
                ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2) * z ^ 2 := by ring
          rw [hrew]; nlinarith only [hz2, hz_pos]
        · linarith only [hz_pos]
      have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      have hz3 : z ^ 3 ≤ z / (53 ^ 2) := by nlinarith only [hz_pos, hz_le, hz2]
      have h_t3 : (29 / 10 : ℝ) * z ^ 2 * (z / 2) * (18 / 100) /
          ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 ≤ (2 / 100 : ℝ) * z := by
        have hrew : (29 / 10 : ℝ) * z ^ 2 * (z / 2) * (18 / 100) /
            ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 =
            ((29 / 10 : ℝ) / 2 * (18 / 100) / ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2) * z ^ 3 := by ring
        rw [hrew]; nlinarith only [hz3, hz_pos]
      have h_t4 : z / 2 * ((32 / 25 : ℝ) * z ^ 2) / (259 / 1000) ≤ (2 / 100 : ℝ) * z := by
        have hrew : z / 2 * ((32 / 25 : ℝ) * z ^ 2) / (259 / 1000) =
            ((16 / 25 : ℝ) / (259 / 1000)) * z ^ 3 := by ring
        rw [hrew]; nlinarith only [hz3, hz_pos]
      have h_t5 : ((1734 / 1000 + 2) / 2 * ((32 / 25 : ℝ) * z ^ 2) + (34 / 100 : ℝ) * z) *
          ((4468 / 1000 : ℝ) * z) / (259 / 1000) ^ 2 ≤ (50 / 100 : ℝ) * z := by
        have hrew : ((1734 / 1000 + 2) / 2 * ((32 / 25 : ℝ) * z ^ 2) + (34 / 100 : ℝ) * z) *
            ((4468 / 1000 : ℝ) * z) / (259 / 1000) ^ 2 =
            ((1734 / 1000 + 2) / 2 * (32 / 25 : ℝ) * (4468 / 1000) / (259 / 1000) ^ 2) * z ^ 3 +
            ((34 / 100 : ℝ) * (4468 / 1000) / (259 / 1000) ^ 2) * z ^ 2 := by ring
        rw [hrew]; nlinarith only [hz2, hz3, hz_pos]
      linarith only [h_lg0_div, h_l1, h_t3, h_t4, h_t5, h_rw_lr, h_max_D, hz_le, hz_pos]
  -- Apply exists_fixedPt_Tmap
  have hstep : l1Norm (Tmap a u₀ - u₀) ≤ (1 - 1 / 2) * ρ := by
    have h := large_step0_bound hm53
    dsimp only [ρ]
    linarith only [h]
  obtain ⟨u, hu_ev, hu_ball, hu_fix⟩ := exists_fixedPt_Tmap a u₀ hu₀_even ρ (1 / 2)
    hρ_pos (by norm_num) (by norm_num) hstep hself₀ hselfMap hlip
  -- Verify side conditions of circulant_of_fixedPt!
  have hy_lo : (1731 / 1000 : ℝ) ≤ yVal a u := hy_lo_bd u hu_ev hu_ball
  have hy_hi : yVal a u ≤ 1734 / 1000 := hy_hi_bd u hu_ev hu_ball
  have hs_pos : 0 < sVal a u := by dsimp only [sVal]; linarith only [hy_lo]
  have hu_norm : l1Norm u ≤ 36 / 100 := by
    have h1 : l1Norm u ≤ l1Norm (u - u₀) + l1Norm u₀ := by simpa using l1Norm_add_le (u - u₀) u₀
    rw [hu₀_norm] at h1; dsimp only [ρ] at hu_ball; linarith only [h1, hu_ball, hu1_abs_hi, hz_le]
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm7
  have hu1_diff : 2 * |u 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (u - u₀) (-k) = (u - u₀) k := fun k => by simp only [Pi.sub_apply, hu_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hu_ball
  have hu1_abs : (128 / 1000 : ℝ) ≤ |u 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (u 1); rw [abs_sub_comm, hu₀_1] at h
    rw [hu₀_1] at hu1_diff
    dsimp only [ρ] at hu1_diff; linarith only [h, hu1_diff, hu1_abs_lo, hz_le]
  have hu1_ne : u 1 ≠ 0 := abs_pos.mp (by linarith only [hu1_abs])
  have hden_pos : 0 < denomVal a u := by
    dsimp only [denomVal]
    nlinarith only [hp1_ge3, hy_lo, hy_hi]
  obtain ⟨hfp0, hfp_ne⟩ := Tmap_fixedPt_eqs a hu_ev hu_fix (by linarith only [hp1_ge3])
    hs_pos.ne' hu1_ne hden_pos.ne'
  have tail_small (k : ZMod m) (hk : k ≠ 1) (hkn : k ≠ -1) : |u k| ≤ 4/100 := by
    have h0 : u₀ k = 0 := by simp [u₀, oneHarm, hk, hkn]
    have hdiff : |(u - u₀) k| ≤ ρ :=
      (abs_le_l1Norm (u - u₀) k).trans hu_ball
    simp only [Pi.sub_apply, h0, sub_zero] at hdiff
    dsimp only [ρ] at hdiff
    linarith only [hdiff, hz_le]
  have hdistinct (k : ℕ) (hk : k = 2 ∨ k = 3) : u 1 ≠ u (k : ZMod m) := by
    have hne := zmod_ne_of_lt (m := m) k 1 (by omega) (by omega) (by omega)
    have hneg := zmod_ne_neg_of_add_lt (m := m) k 1 (by omega) (by omega)
    have hsmall := tail_small (k : ZMod m) (by simpa using hne) (by simpa using hneg)
    intro he
    rw [he] at hu1_abs
    linarith only [hu1_abs, hsmall]
  have hu_k_le : ∀ k : ZMod m, |u k| ≤ 36 / 100 := fun k => (abs_le_l1Norm u k).trans hu_norm
  refine circulant_of_fixedPt a u hu_ev ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simpa using hdistinct 2 (by decide)) (by simpa using hdistinct 3 (by decide))
  · dsimp only [yVal, w0Val, p1Val, Rvec, p2Val, m] at hfp0; push_cast at hfp0 ⊢; linarith only [hfp0]
  · intro k hk
    have h := hfp_ne k hk
    dsimp only [yVal, w0Val, p1Val, sVal, Rvec, p2Val, m] at h; push_cast at h ⊢; linarith only [h]
  · dsimp only [sVal, yVal, w0Val, m] at hs_pos; push_cast at hs_pos ⊢; exact hs_pos
  · have hdiv : (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right hu_norm hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    dsimp only [m] at hdiv; push_cast at hdiv ⊢; linarith only [ha_lo, hdiv]
  · have hdiv : (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right hu_norm hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    dsimp only [m] at hdiv; push_cast at hdiv ⊢; linarith only [ha_hi, hdiv]
  · have hn52 : (52 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hw0_le : |w0Val u| ≤ 36 / 100 := (abs_sum_le_l1Norm u).trans hu_norm
    have hdiv : w0Val u / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc w0Val u / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right (abs_le.mp hw0_le).2 hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    have hu0_lo : -(36 / 100 : ℝ) ≤ u 0 := (abs_le.mp (hu_k_le 0)).1
    dsimp only [w0Val, m] at hdiv; push_cast at hdiv ⊢
    nlinarith only [hn52, ha_lo, hu0_lo, hdiv]
  · intro k _
    have huk : u k ≤ 36 / 100 := (abs_le.mp (hu_k_le k)).2
    dsimp only [yVal, w0Val, m] at hy_lo; push_cast at hy_lo ⊢
    linarith only [hy_lo, huk]

end NeonMorley

theorem OMA.solution : OMA.R_arxiv_2610_01216_R1_H2_R1.H4 := by
  intro n hn _ _ _ _
  obtain ⟨K, hK, hsep⟩ := NeonMorley.large_order (n := n) (by omega)
  obtain ⟨hs, hd, hr, hdet, hw⟩ := (MorleyFeasibility.hasRegularMorley_iff K).mp hK
  exact ⟨K, hs, hd, hr, hdet, hw, hsep⟩
