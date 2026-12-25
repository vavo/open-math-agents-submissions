import OMAStatements.S_mo_119440

-- Credit: @vavo

open OMA.S_mo_119440 MeasureTheory Filter
open scoped ComplexConjugate

private lemma act (r t x : ℂ) (hr : r ≠ 0) (hx : x ≠ 0) (h : x ^ 2 ≠ r ^ 2) :
    Y r t E1 x = r⁻¹ * x ∧
    (∀ a : ℂ, Y r t (fun y => y⁻¹ + a * y) x =
      t * r / x + (t - 1 + a) * x / r) ∧
    (∀ b : ℂ, Y r t (fun y => y ^ 2 + b) x =
      x ^ 2 / r ^ 2 + 1 - t + t * b) := by
  have hd : 1 - (r / x) ^ 2 ≠ 0 := by
    rw [sub_ne_zero, div_pow]
    exact fun e => h (by simpa using (eq_div_iff (pow_ne_zero 2 hx)).mp e)
  unfold Y DL E1
  refine ⟨?_, fun a => ?_, fun b => ?_⟩ <;> field_simp <;> ring

private lemma coeff (r t : ℂ) (hr : r ≠ 0) (ht : t ≠ 0)
    (hd : 1 - r ^ 2 * t ≠ 0) (h1 : (1 : ℂ) ^ 2 ≠ r ^ 2) (h2 : (2 : ℂ) ^ 2 ≠ r ^ 2) :
      (∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ r ^ 2 →
        Y r t E0 x = t * E0 x ∧
        Y r t E1 x = r⁻¹ * E1 x ∧
        Y r t (Em1 r t) x = (t * r) * Em1 r t x ∧
        Y r t (E2 r t) x = (r ^ 2)⁻¹ * E2 r t x) ∧
      (∀ a lam : ℂ, (∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ r ^ 2 →
          Y r t (fun y => y⁻¹ + a * y) x = lam * (x⁻¹ + a * x)) → a = cc r t) ∧
      (∀ b lam : ℂ, (∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ r ^ 2 →
          Y r t (fun y => y ^ 2 + b) x = lam * (x ^ 2 + b)) → b = r ^ 2 * cc r t) ∧
      cc r⁻¹ t⁻¹ = r ^ 2 * cc r t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h
    obtain ⟨u,v,w⟩ := act r t x hr hx h
    refine ⟨by simp [Y, DL, E0], u, ?_, ?_⟩
    · have c : cc r t * (1 - r ^ 2 * t) = 1 - t := div_mul_cancel₀ _ hd
      unfold Em1
      rw [v]
      field_simp
      linear_combination x^2 * c
    · unfold E2
      rw [w]
      unfold cc
      field_simp
      ring
  · intro a l e
    have v := e 1 one_ne_zero h1
    have w := e 2 (by norm_num) h2
    rw [(act r t 1 hr one_ne_zero h1).2.1] at v
    rw [(act r t 2 hr (by norm_num) h2).2.1] at w
    field_simp at v w
    rw [cc, eq_div_iff hd]
    linear_combination ((1 + a)/3) * w - ((1 + 4*a)/3) * v
  · intro b l e
    have v := e 1 one_ne_zero h1
    have w := e 2 (by norm_num) h2
    rw [(act r t 1 hr one_ne_zero h1).2.2] at v
    rw [(act r t 2 hr (by norm_num) h2).2.2] at w
    field_simp at v w
    rw [cc, ← mul_div_assoc, eq_div_iff hd]
    linear_combination ((1 + b)/3) * w - ((4 + b)/3) * v
  · unfold cc
    have he : 1 - r⁻¹ ^ 2 * t⁻¹ ≠ 0 := by
      rw [sub_ne_zero, inv_pow, ← mul_inv, ne_eq, eq_comm, inv_eq_one]
      exact (sub_ne_zero.mp hd).symm
    rw [div_eq_iff he, ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hd]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_119440.main := by
  intro r t ht ht'
  have den (h : 0 ≤ r) (h' : r < 1) : 1 - (r : ℂ)^2 * t ≠ 0 := by
    have hr : r ^ 2 < 1 := by nlinarith
    have hrt : r ^ 2 * t < 1 := by nlinarith
    exact_mod_cast (sub_pos.mpr hrt).ne'
  constructor
  · intro hr hr'
    have hq : r ^ 2 < 1 := by nlinarith
    apply coeff _ _ (by exact_mod_cast hr.ne') (by exact_mod_cast ht.ne') (den hr.le hr')
    · exact_mod_cast (show (1 : ℝ) ^ 2 ≠ r ^ 2 by nlinarith)
    · exact_mod_cast (show (2 : ℝ) ^ 2 ≠ r ^ 2 by nlinarith)
  intro hr hr'
  rintro ⟨μ, hf, hn, hs, hA, hB⟩
  have hunit : ∀ᵐ z ∂μ, ‖z‖ = 1 := ae_iff.mpr hs
  have hi : Integrable (fun z : ℂ => z ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_id.pow 2).aestronglyMeasurable ?_
    filter_upwards [hunit] with z hz
    simp [norm_pow, hz]
  have hA' : (∫ z : ℂ, z ^ 2 + cc r t ∂μ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hA
    filter_upwards [hunit] with z hz
    have e : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have ec : conj (cc r t) = cc r t := by simp [cc]
    change z ^ 2 + cc r t = z * conj (z⁻¹ + cc r t * z)
    rw [map_add, map_inv₀, map_mul, ec, ← eq_inv_of_mul_eq_one_left e]
    linear_combination -cc r t * e
  have hB' : (∫ z : ℂ, z ^ 2 + (r : ℂ)^2 * cc r t ∂μ) = 0 := by
    simpa only [E2, E0, map_one, mul_one] using hB
  rw [integral_add hi (integrable_const _), integral_const] at hA' hB'
  have : NeZero μ := ⟨hn⟩
  have hmass : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  have hd : cc r t ≠ 0 := div_ne_zero (by exact_mod_cast (sub_pos.mpr ht').ne') (den hr hr')
  have hq : (1 : ℂ) ≠ (r : ℂ) ^ 2 := by
    exact_mod_cast (show (1 : ℝ) ≠ r ^ 2 by nlinarith)
  have he : μ.real Set.univ • cc r t = μ.real Set.univ • ((r : ℂ)^2 * cc r t) :=
    add_left_cancel (hA'.trans hB'.symm)
  rw [← sub_eq_zero, ← smul_sub, smul_eq_zero] at he
  exact hq (mul_right_cancel₀ hd ((one_mul _).trans (sub_eq_zero.mp (he.resolve_left hmass))))
