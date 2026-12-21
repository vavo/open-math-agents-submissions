import OMAReductions.R_mo_308960_R1
-- Chart arguments from @xor2k’s merged proof #274785.
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OMA.Mo308960Proof

noncomputable section

open OMA.S_mo_308960
open MvPolynomial

private abbrev MP (k : ℕ) := MvPolynomial (Fin k) ℚ
private abbrev Ex (k : ℕ) := Fin k →₀ ℕ

private def wt {k : ℕ} (w : Fin k → ℕ) (m : Ex k) : ℕ :=
  ∑ i, w i * m i

private lemma wt_add {k : ℕ} (w : Fin k → ℕ) (a b : Ex k) :
    wt w (a + b) = wt w a + wt w b := by
  simp [wt, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma coeff_filter {k : ℕ} (w : Fin k → ℕ) (d : ℕ) (p : MP k) (m : Ex k) :
    coeff m (weightGrading w d p) = if wt w m = d then coeff m p else 0 := by
  classical
  simp only [weightGrading, coeff_sum]
  have h (u : Ex k) :
      coeff m (if wt w u = d then monomial u (coeff u p) else 0) =
        if u = m then (if wt w m = d then coeff m p else 0) else 0 := by
    by_cases hu : u = m
    · subst u
      split <;> simp
    · by_cases hw : wt w u = d <;> simp [hw, hu, coeff_monomial]
  change (∑ u ∈ p.support, coeff m (if wt w u = d then monomial u (coeff u p) else 0)) = _
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_ite_eq']
  split_ifs with hm <;> simp_all

private lemma homog_iff {k : ℕ} {w : Fin k → ℕ} {d : ℕ} {p : MP k} :
    isHomog (weightGrading w) d p ↔ ∀ m ∈ p.support, wt w m = d := by
  constructor
  · intro h m hm
    have hc := congrArg (coeff m) h
    rw [coeff_filter] at hc
    exact by_contra fun hn => (mem_support_iff.mp hm) (by simpa [hn] using hc.symm)
  · intro h
    apply MvPolynomial.ext
    intro m
    rw [coeff_filter]
    by_cases hm : m ∈ p.support
    · simp [h m hm]
    · simp [notMem_support_iff.mp hm]

private lemma weight_ok {k : ℕ} (w : Fin k → ℕ) : isNatGrading (weightGrading w) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d p q
    apply MvPolynomial.ext
    intro m
    simp only [coeff_add, coeff_filter]
    split_ifs <;> simp
  · intro d e p
    apply MvPolynomial.ext
    intro m
    simp only [coeff_filter]
    split_ifs <;> simp_all [coeff_filter]
  · intro p
    let N := p.support.sup (wt w) + 1
    have hh (m : Ex k) (hm : m ∈ p.support) : wt w m < N :=
      Nat.lt_succ_of_le (Finset.le_sup hm)
    refine ⟨N, ?_, ?_⟩
    · intro d hd
      apply MvPolynomial.ext
      intro m
      by_cases hm : m ∈ p.support
      · have : wt w m ≠ d := by have := hh m hm; omega
        simp [coeff_filter, this]
      · simp [coeff_filter, notMem_support_iff.mp hm]
    · apply MvPolynomial.ext
      intro m
      rw [coeff_sum]
      by_cases hm : m ∈ p.support
      · simp only [coeff_filter]
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr (hh m hm)]
      · simp [coeff_filter, notMem_support_iff.mp hm]
  · apply homog_iff.mpr
    intro m hm
    have h : m = 0 := by simpa [coeff_one, Ne.symm] using hm
    subst m
    simp [wt]
  · intro d i j p q
    have h : isHomog (weightGrading w) (i + j)
        (weightGrading w i p * weightGrading w j q) := by
      apply homog_iff.mpr
      intro m hm
      rw [mem_support_iff, coeff_mul] at hm
      obtain ⟨x, hx, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [coeff_filter, coeff_filter] at hn
      split_ifs at hn with h1 h2
      · rw [← Finset.mem_antidiagonal.mp hx, wt_add, h1, h2]
      all_goals simp_all
    apply MvPolynomial.ext
    intro m
    by_cases hd : d = i + j
    · subst d
      rw [if_pos rfl]
      exact congrArg (coeff m) h
    · rw [if_neg hd, coeff_filter]
      by_cases hc : coeff m (weightGrading w i p * weightGrading w j q) = 0
      · simp [hc]
      · rw [if_neg (fun he => hd (he.symm.trans (homog_iff.mp h m (mem_support_iff.mpr hc)))), coeff_zero]

private lemma scale_at {A : Type} [Zero A] (g : ℕ → A → A)
    {m : ℕ} (hm : 0 < m) (d : ℕ) (a : A) :
    scaleGrading m g (m * d) a = g d a := by
  simp [scaleGrading, Nat.mul_div_right _ hm]

private lemma scale_off {A : Type} [Zero A] (g : ℕ → A → A)
    {m d : ℕ} (h : ¬ m ∣ d) (a : A) : scaleGrading m g d a = 0 := by
  simp [scaleGrading, ← Nat.dvd_iff_mod_eq_zero, h]

private lemma scale_sum {A : Type} [CommRing A] (g : ℕ → A → A)
    {m : ℕ} (hm : 0 < m) (a : A) (N : ℕ) :
    (∑ d ∈ Finset.range (m * N), scaleGrading m g d a) =
      ∑ d ∈ Finset.range N, g d a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    calc
      _ = ∑ k ∈ Finset.range m, if k = 0 then g N a else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k = 0
        · subst k
          simpa using scale_at g hm N a
        · have hb := Finset.mem_range.mp hk
          have hmod : (m * N + k) % m = k := by
            rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
          simp [scaleGrading, hmod, h]
      _ = _ := by simp [hm]

private lemma scale_ok {A : Type} [CommRing A] {g : ℕ → A → A}
    (hg : isNatGrading g) {m : ℕ} (hm : 0 < m) : isNatGrading (scaleGrading m g) := by
  obtain ⟨hadd, hproj, hsum, hone, hmul⟩ := hg
  have hz (d : ℕ) : g d 0 = 0 := by
    have h := hadd d 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := g d 0) (by simpa only [add_zero] using h : g d 0 + 0 = g d 0 + g d 0) |>.symm
  have hsz (d : ℕ) : scaleGrading m g d 0 = 0 := by simp [scaleGrading, hz]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    by_cases hd : d % m = 0 <;> simp [scaleGrading, hd, hadd]
  · intro d e a
    by_cases hd : m ∣ d <;> by_cases he : m ∣ e
    · obtain ⟨d, rfl⟩ := hd
      obtain ⟨e, rfl⟩ := he
      simp [scale_at, hm, hproj, Nat.mul_right_inj hm.ne']
    · have h : d ≠ e := fun h => he (h ▸ hd)
      simp [scale_off, he, h, hsz]
    · simp [scale_off, hd]
    · simp [scale_off, hd]
  · intro a
    obtain ⟨N, hb, hs⟩ := hsum a
    refine ⟨m * N, ?_, (scale_sum g hm a N).trans hs⟩
    intro d hd
    by_cases hh : m ∣ d
    · obtain ⟨q, rfl⟩ := hh
      rw [scale_at g hm]
      exact hb q (Nat.le_of_mul_le_mul_left hd hm)
    · exact scale_off g hh a
  · simpa [scaleGrading] using hone
  · intro d i j a b
    by_cases hi : m ∣ i <;> by_cases hj : m ∣ j
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [scale_at g hm, scale_at g hm, ← mul_add]
      by_cases hd : m ∣ d
      · obtain ⟨d, rfl⟩ := hd
        rw [scale_at g hm, hmul]
        simp [Nat.mul_right_inj hm.ne']
      · have hh : d ≠ m * (i + j) := by
          intro h
          exact hd (h ▸ dvd_mul_right m (i + j))
        rw [scale_off g hd, if_neg hh]
    all_goals simp [scale_off, hi, hj, hsz]

private lemma scale_comp {A : Type} [Zero A] (g : ℕ → A → A)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    scaleGrading m (scaleGrading n g) = scaleGrading (m * n) g := by
  funext d a
  by_cases hd : m ∣ d
  · obtain ⟨q, rfl⟩ := hd
    rw [scale_at _ hm]
    by_cases hq : n ∣ q
    · obtain ⟨j, rfl⟩ := hq
      rw [← mul_assoc, scale_at _ (Nat.mul_pos hm hn), scale_at _ hn]
    · have h : ¬ m * n ∣ m * q := by
        rintro ⟨j, hj⟩
        exact hq ⟨j, (Nat.mul_right_inj hm.ne').mp (by rwa [mul_assoc] at hj)⟩
      rw [scale_off _ hq, scale_off _ h]
  · rw [scale_off _ hd, scale_off _ (fun h => hd (dvd_trans (dvd_mul_right m n) h))]

private lemma scale_point {A : Type} [CommRing A] (g : ℕ → A → A)
    {m : ℕ} (hm : 0 < m) (P : A → Prop) :
    isProjPoint (scaleGrading m g) P ↔ isProjPoint g P := by
  constructor <;> rintro ⟨h0, ha, hp, h1, hpr, hh, ⟨x, hx, hnx⟩⟩
  · exact ⟨h0, ha, hp, h1, hpr, fun a h d => by
      simpa [scale_at, hm] using hh a h (m * d),
      ⟨x, by simpa [isIrrelevant, scaleGrading] using hx, hnx⟩⟩
  · refine ⟨h0, ha, hp, h1, hpr, ?_, ⟨x, by simpa [isIrrelevant, scaleGrading] using hx, hnx⟩⟩
    intro a h d
    by_cases hd : m ∣ d
    · obtain ⟨d, rfl⟩ := hd
      simpa [scale_at, hm] using hh a h d
    · simpa [scale_off g hd] using h0

private noncomputable def ex2 (i j : ℕ) : Ex 2 := Finsupp.single 0 i + Finsupp.single 1 j
private noncomputable def ex3 (i j k : ℕ) : Ex 3 := Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

@[simp] private lemma ex2_zero (i j : ℕ) : ex2 i j 0 = i := by simp [ex2]
@[simp] private lemma ex2_one (i j : ℕ) : ex2 i j 1 = j := by simp [ex2]
@[simp] private lemma ex3_zero (i j k : ℕ) : ex3 i j k 0 = i := by simp [ex3]
@[simp] private lemma ex3_one (i j k : ℕ) : ex3 i j k 1 = j := by simp [ex3]
@[simp] private lemma ex3_two (i j k : ℕ) : ex3 i j k 2 = k := by simp [ex3]

private lemma ex2_eta (m : Ex 2) : ex2 (m 0) (m 1) = m := by
  ext i
  fin_cases i <;> simp

private def w2 (a b : ℕ) (i : Fin 2) := if i = 0 then a else b
private def w3 (n : ℕ) (i : Fin 3) := if i = 2 then n else 1

private lemma wt2 (a b : ℕ) (m : Ex 2) : wt (w2 a b) m = a * m 0 + b * m 1 := by
  simp [wt, w2, Fin.sum_univ_two]

private lemma wt3 (n : ℕ) (m : Ex 3) : wt (w3 n) m = m 0 + m 1 + n * m 2 := by
  simp [wt, w3, Fin.sum_univ_three, add_assoc]

private lemma supp_mono {k : ℕ} {u m : Ex k} {c : ℚ}
    (hm : m ∈ (monomial u c).support) : u = m := by
  rw [mem_support_iff, coeff_monomial] at hm
  split_ifs at hm with h
  · exact h
  · exact (hm rfl).elim

private lemma sum_homog {ι : Type*} {k d : ℕ} (w : Fin k → ℕ) (s : Finset ι)
    (e : ι → Ex k) (c : ι → ℚ) (h : ∀ i ∈ s, wt w (e i) = d) :
    isHomog (weightGrading w) d (∑ i ∈ s, monomial (e i) (c i)) := by
  classical
  apply homog_iff.mpr
  intro m hm
  rw [mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← supp_mono (mem_support_iff.mpr hn)]
  exact h i hi

private lemma ev2_mono (m : Ex 2) (c : ℚ) :
    eval2AtX1 (monomial m c) = Polynomial.monomial (m 1) c := by
  rw [eval2AtX1, coe_eval₂Hom, eval₂_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp [Fin.prod_univ_two, Polynomial.C_mul_X_pow_eq_monomial]

private lemma evX_mono (m : Ex 3) (c : ℚ) :
    eval3AtX1 (monomial m c) = monomial (ex2 (m 1) (m 2)) c := by
  rw [eval3AtX1, coe_eval₂Hom, eval₂_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp [Fin.prod_univ_three, X_pow_eq_monomial, ex2, monomial_mul, C_mul_monomial]

private lemma evZ_mono (m : Ex 3) (c : ℚ) :
    eval3AtZ1 (monomial m c) = monomial (ex2 (m 0) (m 1)) c := by
  rw [eval3AtZ1, coe_eval₂Hom, eval₂_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp [Fin.prod_univ_three, X_pow_eq_monomial, ex2, monomial_mul, C_mul_monomial]

private lemma proj_zero (P : MP 2 → Prop) :
    ¬ isProjPoint (weightGrading (fun _ : Fin 2 => 0)) P := by
  rintro ⟨h0, _, _, _, _, _, f, hf, hnf⟩
  have he : isHomog (weightGrading (fun _ : Fin 2 => 0)) 0 f :=
    homog_iff.mpr (by simp [wt])
  have : f = 0 := he.symm.trans hf
  exact hnf (this ▸ h0)

private lemma proj_cover (a b : ℕ) (P : MP 2 → Prop)
    (hp : isProjPoint (weightGrading (w2 a b)) P) (h0 : P (X 0))
    (h1 : b ≠ 0 → P (X 1)) : False := by
  obtain ⟨hz, ha, hmul, _, _, _, f, hf, hnf⟩ := hp
  apply hnf
  conv => arg 1; rw [f.as_sum]
  refine Finset.sum_induction _ P ha hz ?_
  intro m hm
  have hdeg : wt (w2 a b) m ≠ 0 := by
    intro hd
    have hc := congrArg (coeff m) hf
    rw [coeff_filter, if_pos hd, coeff_zero] at hc
    exact (mem_support_iff.mp hm) hc
  rw [wt2] at hdeg
  have fac (i : Fin 2) (hi : 0 < m i) (hx : P (X i)) :
      P (monomial m (coeff m f)) := by
    nth_rw 1 [← Finsupp.erase_add_single i m]
    rw [monomial_add_single, ← Nat.sub_add_cancel hi, pow_succ]
    rw [← mul_assoc]
    exact hmul _ _ hx
  by_cases hm0 : m 0 = 0
  · have hb : b ≠ 0 := by intro h; simp [h, hm0] at hdeg
    have hm1 : 0 < m 1 := by
      by_contra! h
      simp [hm0, Nat.eq_zero_of_le_zero h] at hdeg
    exact fac 1 hm1 (h1 hb)
  · exact fac 0 (Nat.pos_of_ne_zero hm0) h0

private lemma chart2_bridge (a b : ℕ) (p : Polynomial ℚ) :
    p ∈ chart2X a b ↔
      ∃ (k : ℕ) (f : MP 2), isHomog (weightGrading (w2 a b)) (k * a) f ∧ eval2AtX1 f = p := by
  constructor
  · intro hp
    let q (j : ℕ) := (b * j) / a
    let k := p.support.sup q
    let e (j : ℕ) := ex2 (k - q j) j
    refine ⟨k, ∑ j ∈ p.support, monomial (e j) (p.coeff j), ?_, ?_⟩
    · apply sum_homog
      intro j hj
      have hq : q j ≤ k := Finset.le_sup hj
      have hq' : a * q j = b * j := Nat.mul_div_cancel' (hp j hj)
      simp only [wt2, e, ex2_zero, ex2_one]
      rw [← hq', ← mul_add, Nat.sub_add_cancel hq, mul_comm]
    · simp only [map_sum, ev2_mono, e, ex2_one]
      exact p.as_sum_support.symm
  · rintro ⟨k, f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    apply sum_mem
    intro m hm
    rw [ev2_mono]
    intro j hj
    have hj' := Finset.mem_singleton.mp (Polynomial.support_monomial_subset _ _ hj)
    subst j
    have hd := homog_iff.mp hf m hm
    rw [wt2, mul_comm k a] at hd
    exact (Nat.dvd_add_iff_right (dvd_mul_right a (m 0))).mpr (hd ▸ dvd_mul_right a k)

private lemma chartX_lift (n : ℕ) (p : MP 2) :
    ∃ (k : ℕ) (f : MP 3), isHomog (weightGrading (w3 n)) k f ∧ eval3AtX1 f = p := by
  let q (m : Ex 2) := m 0 + n * m 1
  let k := p.support.sup q
  let e (m : Ex 2) := ex3 (k - q m) (m 0) (m 1)
  refine ⟨k, ∑ m ∈ p.support, monomial (e m) (coeff m p), ?_, ?_⟩
  · apply sum_homog
    intro m hm
    have hq : q m ≤ k := Finset.le_sup hm
    simp only [wt3, e, ex3_zero, ex3_one, ex3_two]
    change k - q m + m 0 + n * m 1 = k
    rw [add_assoc, ← show q m = m 0 + n * m 1 from rfl, Nat.sub_add_cancel hq]
  · simpa only [map_sum, evX_mono, e, ex3_one, ex3_two, ex2_eta] using p.as_sum.symm

private lemma chartZ_bridge (n : ℕ) (p : MP 2) :
    p ∈ veroneseChart n ↔
      ∃ (k : ℕ) (f : MP 3), isHomog (weightGrading (w3 n)) (k * n) f ∧ eval3AtZ1 f = p := by
  constructor
  · intro hp
    let q (m : Ex 2) := (m 0 + m 1) / n
    let k := p.support.sup q
    let e (m : Ex 2) := ex3 (m 0) (m 1) (k - q m)
    refine ⟨k, ∑ m ∈ p.support, monomial (e m) (coeff m p), ?_, ?_⟩
    · apply sum_homog
      intro m hm
      have hq : q m ≤ k := Finset.le_sup hm
      have hq' : n * q m = m 0 + m 1 := Nat.mul_div_cancel' (hp m hm)
      simp only [wt3, e, ex3_zero, ex3_one, ex3_two]
      rw [← hq', ← mul_add, Nat.add_sub_of_le hq, mul_comm]
    · simpa only [map_sum, evZ_mono, e, ex3_zero, ex3_one, ex2_eta] using p.as_sum.symm
  · rintro ⟨k, f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    apply sum_mem
    intro m hm
    rw [evZ_mono]
    intro j hj
    rw [← supp_mono hj, ex2_zero, ex2_one]
    have hd := homog_iff.mp hf m hm
    rw [wt3] at hd
    exact (Nat.dvd_add_iff_left (dvd_mul_right n (m 2))).mpr (hd ▸ dvd_mul_left n k)

private lemma chart2_equiv (a b : ℕ) (ha : 0 < a) :
    Nonempty (chart2X a b ≃+* Polynomial ℚ) := by
  classical
  let g := a.gcd b
  let r := a / g
  let s := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have har : g * r = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbs : g * s = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hr : 0 < r := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at har
    omega
  have hcop : r.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hd (j : ℕ) : a ∣ b * j ↔ r ∣ j := by
    rw [← har, ← hbs, mul_assoc, mul_dvd_mul_iff_left hg.ne']
    exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h s⟩
  let F : Polynomial ℚ →+* chart2X a b :=
    (Polynomial.expand ℚ r).toRingHom.codRestrict _ (fun p j hj => by
      change j ∈ (Polynomial.expand ℚ r p).support at hj
      rw [Polynomial.mem_support_iff, Polynomial.coeff_expand hr] at hj
      by_cases h : r ∣ j
      · exact (hd j).mpr h
      · simp [h] at hj)
  refine ⟨(RingEquiv.ofBijective F ⟨?_, ?_⟩).symm⟩
  · intro p q hpq
    ext i
    have h := congrArg (fun z : chart2X a b => z.1.coeff (r * i)) hpq
    simpa [F, Polynomial.coeff_expand_mul' hr] using h
  · intro p
    refine ⟨∑ j ∈ p.1.support, Polynomial.monomial (j / r) (p.1.coeff j), ?_⟩
    apply Subtype.ext
    change Polynomial.expand ℚ r _ = _
    rw [map_sum]
    conv_rhs => rw [p.1.as_sum_support]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Polynomial.expand_monomial, mul_comm, Nat.mul_div_cancel' ((hd j).mp (p.2 j hj))]

end
end OMA.Mo308960Proof

open OMA.S_mo_308960 OMA.Mo308960Proof in
theorem OMA.solution : OMA.R_mo_308960_R1.H1 := by
  intro a b ha _
  exact chart2_equiv a b ha
