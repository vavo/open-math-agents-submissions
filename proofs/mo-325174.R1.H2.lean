import OMAReductions.R_mo_325174_R1
-- Adapted from @kent234535's #263063. On the origin chart the inverse
-- sends each remaining coordinate to the corresponding ratio class.
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.P_mo_325174

open OMA.S_mo_325174

/-! ### Section 1: Krull dimension, integral extensions, transcendence degree, and prime heights -/

section KrullTrdeg

lemma ringKrullDim_field (k : Type*) [Field k] : ringKrullDim k = 0 := by
  have h0 : Ring.KrullDimLE 0 k := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    have hbot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI.ne_top
    rw [hbot]
    exact Ideal.bot_isMaximal
  exact le_antisymm (by simpa using Ring.krullDimLE_iff.mp h0) ringKrullDim_nonneg_of_nontrivial

lemma ringKrullDim_mvPolynomial_field (k : Type*) [Field k] (ι : Type*) [Finite ι] :
    ringKrullDim (MvPolynomial ι k) = (Nat.card ι : ℕ) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_field, zero_add]

lemma ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  let q : LTSeries (PrimeSpectrum R) :=
    { length := p.length
      toFun := fun i => PrimeSpectrum.comap (algebraMap R S) (p i)
      step := fun i => by
        change (p i.castSucc).asIdeal.comap (algebraMap R S) <
          (p i.succ).asIdeal.comap (algebraMap R S)
        exact Ideal.IsIntegral.comap_lt_comap (p.step i) }
  exact le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : WithBot ℕ∞)) q

lemma ringKrullDim_ge_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  have hex : ∀ m (hm : m ≤ p.length),
      ∃ q : Fin (m + 1) → PrimeSpectrum S,
        (∀ i : Fin m, q i.castSucc < q i.succ) ∧
        (∀ i : Fin (m + 1),
          (q i).asIdeal.comap (algebraMap R S) =
            (p ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) hm)⟩).asIdeal) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hle : (⊥ : Ideal S).comap (algebraMap R S) ≤ (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal := by
        intro x hx
        have h0 : algebraMap R S x = 0 := hx
        have hx0 : x = 0 := hinj (by simpa using h0)
        rw [hx0]
        exact (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal.zero_mem
      obtain ⟨Q, _, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal
          (⊥ : Ideal S) hle
      refine ⟨fun _ => ⟨Q, hQprime⟩, fun i => Fin.elim0 i, fun i => ?_⟩
      have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
      have hidx : (⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) (Nat.zero_le _))⟩ :
          Fin (p.length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
      rw [hidx]
      exact hQcomap
    | succ m ih =>
      intro hm
      obtain ⟨q, hq_step, hq_comap⟩ := ih (Nat.le_of_succ_le hm)
      have hlast_comap : (q (Fin.last m)).asIdeal.comap (algebraMap R S) =
          (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩).asIdeal := by
        simpa [Fin.val_last] using hq_comap (Fin.last m)
      have hlast_le : (q (Fin.last m)).asIdeal.comap (algebraMap R S) ≤
          (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal := by
        rw [hlast_comap]
        have hlt : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (p.length + 1)) <
            ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Nat.lt_succ_self m
        exact le_of_lt (p.strictMono hlt)
      obtain ⟨Q, hleQ, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral
          (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal (q (Fin.last m)).asIdeal hlast_le
      refine ⟨Fin.snoc q ⟨Q, hQprime⟩, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hc : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
          have hs : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last]
          change (q (Fin.last m)).asIdeal < Q
          refine lt_of_le_of_ne hleQ fun heq => ?_
          have hcomap_eq : (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩).asIdeal =
              (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal := by
            rw [← hlast_comap, heq, hQcomap]
          have hlt : (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩).asIdeal <
              (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal :=
            p.strictMono (Nat.lt_succ_self m)
          exact (ne_of_lt hlt) hcomap_eq
        · intro j
          have hc : j.castSucc.castSucc = (j.castSucc).castSucc := rfl
          have hs : j.castSucc.succ = j.succ.castSucc := Fin.succ_castSucc j
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hq_step j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          simpa [Fin.val_last] using hQcomap
        · intro j
          rw [Fin.snoc_castSucc]
          simpa [Fin.val_castSucc] using hq_comap j
  obtain ⟨q, hq_step, _⟩ := hex p.length le_rfl
  let s : LTSeries (PrimeSpectrum S) :=
    { length := p.length
      toFun := q
      step := hq_step }
  exact le_iSup (fun t : LTSeries (PrimeSpectrum S) => (t.length : WithBot ℕ∞)) s

lemma ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S :=
  le_antisymm (ringKrullDim_ge_of_isIntegral_of_injective hinj) ringKrullDim_le_of_isIntegral

lemma ringKrullDim_eq_trdeg_of_finiteType {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ s : ℕ, ringKrullDim A = (s : ℕ) ∧ Algebra.trdeg k A = (s : Cardinal) := by
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hgint⟩
  have hdim : ringKrullDim A = (s : ℕ) := by
    rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin s) k) (S := A) hginj]
    simpa using ringKrullDim_mvPolynomial_field k (Fin s)
  have hind : AlgebraicIndependent k (fun i : Fin s => g (MvPolynomial.X i)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : MvPolynomial.aeval (fun i : Fin s => g (MvPolynomial.X i)) = g := by
      ext i
      simp
    rw [hcomp]
    exact hginj
  have hmem_range : Algebra.adjoin k (Set.range (fun i : Fin s => g (MvPolynomial.X i))) =
      g.range := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, rfl⟩
    · rintro _ ⟨p, rfl⟩
      induction p using MvPolynomial.induction_on with
      | C c =>
        change g (algebraMap k (MvPolynomial (Fin s) k) c) ∈ _
        rw [AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ c
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have halg : Algebra.IsAlgebraic
      (Algebra.adjoin k (Set.range (fun i : Fin s => g (MvPolynomial.X i)))) A := by
    constructor
    intro x
    obtain ⟨P, hPmonic, hPx⟩ := hgint x
    let e : MvPolynomial (Fin s) k ≃ₐ[k]
        Algebra.adjoin k (Set.range (fun i : Fin s => g (MvPolynomial.X i))) :=
      (AlgEquiv.ofInjective g hginj).trans (Subalgebra.equivOfEq _ _ hmem_range.symm)
    refine ⟨P.map e.toRingHom, ?_, ?_⟩
    · intro h0
      have h0' : P.map e.toRingHom = (0 : Polynomial (MvPolynomial (Fin s) k)).map e.toRingHom := by
        simpa using h0
      exact hPmonic.ne_zero (Polynomial.map_injective e.toRingHom e.injective h0')
    · have h1 : Polynomial.aeval x (P.map e.toRingHom) = Polynomial.eval₂ g.toRingHom x P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      rw [h1]
      exact hPx
  have hle1 : (s : Cardinal) ≤ Algebra.trdeg k A := by
    have h := AlgebraicIndependent.lift_cardinalMk_le_trdeg hind
    simpa using h
  have hle2 : Algebra.trdeg k A ≤ (s : Cardinal) := by
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk
      (R := k) (A := A) (s := Set.range (fun i : Fin s => g (MvPolynomial.X i)))
    have hcard : Cardinal.mk (Set.range (fun i : Fin s => g (MvPolynomial.X i))) ≤ (s : Cardinal) := by
      have h1 := Cardinal.mk_range_le_lift (f := fun i : Fin s => g (MvPolynomial.X i))
      simpa using h1
    exact h.trans hcard
  exact ⟨s, hdim, le_antisymm hle2 hle1⟩

lemma trdeg_fractionRing_eq {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] :
    Algebra.trdeg k (FractionRing A) = Algebra.trdeg k A := by
  have h0 : Algebra.trdeg A (FractionRing A) = 0 := by
    apply le_antisymm _ zero_le
    unfold Algebra.trdeg
    refine ciSup_le fun ⟨s, hs⟩ => ?_
    rw [nonpos_iff_eq_zero, Cardinal.mk_eq_zero_iff]
    refine ⟨fun ⟨x, hxs⟩ => ?_⟩
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have hind_x : AlgebraicIndependent A (fun _ : Unit => x) :=
      hs.comp (fun _ => ⟨x, hxs⟩) (fun _ _ _ => rfl)
    have hpoly : MvPolynomial.aeval (fun _ : Unit => x)
        (MvPolynomial.C (b : A) * MvPolynomial.X () - MvPolynomial.C a) = 0 := by
      simp only [map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      rw [← hx, IsLocalization.mk'_spec' (FractionRing A) a b, sub_self]
    have htriv := (algebraicIndependent_iff.mp hind_x)
      (MvPolynomial.C (b : A) * MvPolynomial.X () - MvPolynomial.C a) hpoly
    have hcoeff := congr_arg (fun p => MvPolynomial.coeff (Finsupp.single () 1) p) htriv
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
      MvPolynomial.coeff_zero] at hcoeff
    have h0ne : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    rw [if_pos rfl, if_neg h0ne, mul_one, sub_zero] at hcoeff
    exact nonZeroDivisors.ne_zero b.2 hcoeff
  have hadd := trdeg_add_eq k A (A := FractionRing A)
  rw [h0, add_zero] at hadd
  exact hadd.symm

lemma ringKrullDim_eq_of_subalgebra_fractionRing {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (B : Subalgebra A (FractionRing A))
    [Algebra.FiniteType k B] :
    ringKrullDim B = ringKrullDim A := by
  obtain ⟨sA, hdimA, htrA⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := A)
  obtain ⟨sB, hdimB, htrB⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := B)
  have hle1 : Algebra.trdeg k A ≤ Algebra.trdeg k B := by
    have hinj : Function.Injective (IsScalarTower.toAlgHom k A B) := by
      intro x y hxy
      have h1 : algebraMap A (FractionRing A) x = algebraMap A (FractionRing A) y :=
        congr_arg Subtype.val hxy
      exact IsFractionRing.injective A (FractionRing A) h1
    exact trdeg_le_of_injective (IsScalarTower.toAlgHom k A B) hinj
  have hle2 : Algebra.trdeg k B ≤ Algebra.trdeg k (FractionRing A) :=
    trdeg_le_of_injective (B.restrictScalars k).val Subtype.val_injective
  rw [trdeg_fractionRing_eq] at hle2
  have htrEq : Algebra.trdeg k B = Algebra.trdeg k A := le_antisymm hle2 hle1
  rw [htrB, htrA] at htrEq
  have hs : sB = sA := Nat.cast_injective htrEq
  rw [hdimB, hdimA, hs]

lemma height_add_ringKrullDim_quotient_le {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) ≤ ringKrullDim A := by
  by_cases htop : P.height = ⊤
  · have hle : (P.height : WithBot ℕ∞) ≤ ringKrullDim A :=
      Ideal.height_le_ringKrullDim_of_isPrime
    rw [htop] at hle
    have hAtop : ringKrullDim A = ⊤ := top_unique hle
    rw [hAtop]
    exact le_top
  · have : P.FiniteHeight := ⟨Or.inr htop⟩
    obtain ⟨p, hp_last, hp_len⟩ := Ideal.exists_ltSeries_length_eq_height P
    unfold ringKrullDim Order.krullDim
    have hstep : ∀ q : LTSeries (PrimeSpectrum (A ⧸ P)),
        ((P.height : ℕ∞) : WithBot ℕ∞) + (q.length : WithBot ℕ∞) ≤
          ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) := by
      intro q
      let q' : LTSeries (PrimeSpectrum A) :=
        { length := q.length
          toFun := fun i => PrimeSpectrum.comap (Ideal.Quotient.mk P) (q i)
          step := fun i => by
            have hlt := q.step i
            change (q i.castSucc).asIdeal.comap (Ideal.Quotient.mk P) <
              (q i.succ).asIdeal.comap (Ideal.Quotient.mk P)
            refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hlt)) fun heq => ?_
            have hmap : (q i.castSucc).asIdeal = (q i.succ).asIdeal := by
              rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (q i.castSucc).asIdeal,
                ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (q i.succ).asIdeal, heq]
            exact (ne_of_lt hlt) hmap }
      have hP_le_q0 : p.last ≤ q'.head := by
        change p.last.asIdeal ≤ (q 0).asIdeal.comap (Ideal.Quotient.mk P)
        rw [hp_last]
        intro x hx
        show Ideal.Quotient.mk P x ∈ (q 0).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact (q 0).asIdeal.zero_mem
      have hp_len' : ((P.height : ℕ∞) : WithBot ℕ∞) = (p.length : WithBot ℕ∞) := by
        exact_mod_cast hp_len.symm
      by_cases heq : p.last = q'.head
      · let c := p.smash q' heq
        have hlen : c.length = p.length + q.length := rfl
        calc ((P.height : ℕ∞) : WithBot ℕ∞) + (q.length : WithBot ℕ∞)
            = (p.length : WithBot ℕ∞) + (q.length : WithBot ℕ∞) := by rw [hp_len']
          _ = (c.length : WithBot ℕ∞) := by rw [hlen]; norm_cast
          _ ≤ ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) :=
              le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) c
      · have hlt : p.last < q'.head := lt_of_le_of_ne hP_le_q0 heq
        let c := p.append q' hlt
        have hlen : c.length = p.length + q.length + 1 := rfl
        calc ((P.height : ℕ∞) : WithBot ℕ∞) + (q.length : WithBot ℕ∞)
            = (p.length : WithBot ℕ∞) + (q.length : WithBot ℕ∞) := by rw [hp_len']
          _ ≤ (c.length : WithBot ℕ∞) := by
              rw [hlen]
              norm_cast
              omega
          _ ≤ ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) :=
              le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) c
    cases hval : ⨆ q : LTSeries (PrimeSpectrum (A ⧸ P)), (q.length : WithBot ℕ∞) with
    | bot =>
      rw [WithBot.add_bot]
      exact bot_le
    | coe v =>
      cases hS : ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) with
      | bot =>
        exfalso
        have hp0 : (p.length : WithBot ℕ∞) ≤ ⊥ :=
          hS ▸ le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) p
        exact absurd hp0 (by simp)
      | coe w =>
        cases w with
        | top => exact le_top
        | coe wn =>
          have hpn : p.length ≤ wn := by
            have hp' : (p.length : WithBot ℕ∞) ≤ ((wn : ℕ∞) : WithBot ℕ∞) := by
              rw [← hS]
              exact le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) p
            exact_mod_cast hp'
          have hv_le : v ≤ ((wn - p.length : ℕ) : ℕ∞) := by
            have hle' : (v : WithBot ℕ∞) ≤ (((wn - p.length : ℕ) : ℕ∞) : WithBot ℕ∞) := by
              rw [← hval]
              refine iSup_le fun q => ?_
              have hq := hstep q
              rw [hS, ← hp_len] at hq
              have hqn : p.length + q.length ≤ wn := by exact_mod_cast hq
              have : q.length ≤ wn - p.length := by omega
              exact_mod_cast this
            exact_mod_cast hle'
          have hadd_le : P.height + v ≤ (wn : ℕ∞) := by
            rw [← hp_len]
            calc (p.length : ℕ∞) + v
                ≤ (p.length : ℕ∞) + ((wn - p.length : ℕ) : ℕ∞) := add_le_add_right hv_le _
              _ = ((p.length + (wn - p.length) : ℕ) : ℕ∞) := by norm_cast
              _ = (wn : ℕ∞) := by congr 1; omega
          exact_mod_cast hadd_le

lemma height_ge_of_ltSeries {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (s : LTSeries (PrimeSpectrum A)) (hlast : s.last.asIdeal ≤ P) :
    (s.length : ℕ∞) ≤ P.height := by
  have h1 : (s.length : ℕ∞) ≤ Order.height s.last := by
    unfold Order.height
    exact le_iSup₂ (f := fun (t : LTSeries (PrimeSpectrum A)) (_ : t.last ≤ s.last) =>
      (t.length : ℕ∞)) s le_rfl
  have h2 : Order.height s.last = s.last.asIdeal.height :=
    (PrimeSpectrum.height_eq_orderHeight s.last).symm
  rw [h2] at h1
  exact h1.trans (Ideal.height_mono hlast)

end KrullTrdeg

/-! ### Section 2: Blow-up chart finiteness, Part (1a), Part (4), and Part (3a) -/

section GeneralBounds

lemma blowupChart_finiteType {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A) (a : A) :
    Algebra.FiniteType k (blowupChart A I a) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hgen : blowupChart A I a =
      Algebra.adjoin A
        (s.image (fun b : A => algebraMap A (FractionRing A) b /
          algebraMap A (FractionRing A) a) : Set (FractionRing A)) := by
    apply le_antisymm
    · rw [blowupChart, Algebra.adjoin_le_iff]
      rintro x ⟨b, hb, rfl⟩
      rw [← hs] at hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      · simp [zero_div]
      · intro y z _ _ hy hz
        rw [map_add, add_div]
        exact add_mem hy hz
      · intro r y _ hy
        rw [smul_eq_mul, map_mul, mul_div_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ r) hy
    · rw [Algebra.adjoin_le_iff]
      rintro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨b, hs ▸ Ideal.subset_span hb, rfl⟩
  have hftA : Algebra.FiniteType A (blowupChart A I a) := by
    rw [hgen]
    exact Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet _)
  exact Algebra.FiniteType.trans (R := k) (S := A) (A := blowupChart A I a) inferInstance hftA

lemma chartFiberDim_le_zero_of_not_le {A : Type*} [CommRing A] [IsDomain A]
    (I m : Ideal A) [m.IsMaximal] {a : A} (_haI : a ∈ I) (ha0 : a ≠ 0) (hnot : ¬ I ≤ m) :
    chartFiberDim A I m a ≤ (0 : WithBot ℕ∞) := by
  set B := blowupChart A I a
  set J := Ideal.map (algebraMap A B) m
  by_cases ham : a ∈ m
  · obtain ⟨b, hbI, hbm⟩ := SetLike.not_le_iff_exists.mp hnot
    have hba : algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a ∈ B :=
      Algebra.subset_adjoin ⟨b, hbI, rfl⟩
    have hmul : algebraMap A B a * ⟨_, hba⟩ = algebraMap A B b := by
      apply Subtype.ext
      change algebraMap A (FractionRing A) a *
        (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a) =
        algebraMap A (FractionRing A) b
      have ha_ne : algebraMap A (FractionRing A) a ≠ 0 := by
        intro h
        exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h))
      exact mul_div_cancel₀ _ ha_ne
    have hbJ : algebraMap A B b ∈ J := by
      rw [← hmul]
      exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ ham)
    have hsup : m ⊔ Ideal.span {b} = ⊤ := by
      by_contra hne
      have hle : m = m ⊔ Ideal.span {b} := Ideal.IsMaximal.eq_of_le ‹m.IsMaximal› hne le_sup_left
      exact hbm (hle ▸ (le_sup_right : Ideal.span {b} ≤ m ⊔ Ideal.span {b}) (Ideal.subset_span rfl))
    have h1 : (1 : B) ∈ J := by
      have hmem : (1 : A) ∈ m ⊔ Ideal.span {b} := hsup ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hmem
      obtain ⟨y, hy, z, hz, hyz⟩ := hmem
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      have h1' : algebraMap A B (y + b * c) = 1 := by rw [hyz, map_one]
      rw [← h1', map_add, map_mul]
      exact J.add_mem (Ideal.mem_map_of_mem _ hy) (J.mul_mem_right _ hbJ)
    have hJtop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J h1 isUnit_one
    have : Subsingleton (B ⧸ J) := by
      rw [hJtop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [chartFiberDim, ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · have hsup : Ideal.span {a} ⊔ m = ⊤ := by
      by_contra hne
      have hle : m = Ideal.span {a} ⊔ m := Ideal.IsMaximal.eq_of_le ‹m.IsMaximal› hne le_sup_right
      exact ham (hle ▸ (le_sup_left : Ideal.span {a} ≤ Ideal.span {a} ⊔ m) (Ideal.subset_span rfl))
    have h1 : (1 : A) ∈ Ideal.span {a} ⊔ m := hsup ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨z, hz, y, hy, hzy⟩ := h1
    rw [Ideal.mem_span_singleton] at hz
    obtain ⟨u, rfl⟩ := hz
    have hsurj : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap A B)) := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hmem : ∀ (z : FractionRing A) (hz : z ∈ B),
          ∃ r : A, Ideal.Quotient.mk J ⟨z, hz⟩ = Ideal.Quotient.mk J (algebraMap A B r) := by
        intro z hz
        induction hz using Algebra.adjoin_induction with
        | mem w hw =>
          obtain ⟨b, hbI, rfl⟩ := hw
          refine ⟨u * b, ?_⟩
          rw [Ideal.Quotient.eq]
          have ha_ne : algebraMap A (FractionRing A) a ≠ 0 := by
            intro h
            exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h))
          have hsub : (⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
              Algebra.subset_adjoin ⟨b, hbI, rfl⟩⟩ : B) - algebraMap A B (u * b) =
              algebraMap A B y * ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
                Algebra.subset_adjoin ⟨b, hbI, rfl⟩⟩ := by
            apply Subtype.ext
            change algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a -
              algebraMap A (FractionRing A) (u * b) =
              algebraMap A (FractionRing A) y *
                (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a)
            have hzy' : algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) u +
                algebraMap A (FractionRing A) y = 1 := by
              rw [← map_mul, ← map_add, hzy, map_one]
            field_simp [ha_ne]
            have h1' : algebraMap A (FractionRing A) y =
                1 - algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) u :=
              eq_sub_of_add_eq' hzy'
            rw [h1', map_mul]
            ring
          rw [hsub]
          exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ hy)
        | algebraMap r =>
          exact ⟨r, rfl⟩
        | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
          obtain ⟨r₁, hr₁⟩ := ih₁
          obtain ⟨r₂, hr₂⟩ := ih₂
          refine ⟨r₁ + r₂, ?_⟩
          change Ideal.Quotient.mk J (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) = _
          rw [map_add, hr₁, hr₂, ← map_add, ← map_add]
        | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
          obtain ⟨r₁, hr₁⟩ := ih₁
          obtain ⟨r₂, hr₂⟩ := ih₂
          refine ⟨r₁ * r₂, ?_⟩
          change Ideal.Quotient.mk J (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = _
          rw [map_mul, hr₁, hr₂, ← map_mul, ← map_mul]
      obtain ⟨r, hr⟩ := hmem x hx
      exact ⟨r, hr.symm⟩
    let f : A ⧸ m →+* B ⧸ J :=
      Ideal.Quotient.lift m ((Ideal.Quotient.mk J).comp (algebraMap A B)) fun x hx => by
        simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hx
    have hf_surj : Function.Surjective f := by
      intro q
      obtain ⟨r, hr⟩ := hsurj q
      exact ⟨Ideal.Quotient.mk m r, hr⟩
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    calc chartFiberDim A I m a
        = ringKrullDim (B ⧸ J) := rfl
      _ ≤ ringKrullDim (A ⧸ m) := ringKrullDim_le_of_surjective f hf_surj
      _ = 0 := ringKrullDim_field (A ⧸ m)

lemma part1a_main {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (d : ℕ) (hdim : ringKrullDim A = (d : ℕ))
    (I : Ideal A) (hI : I.IsPrime) (hI0 : I ≠ ⊥) :
    maxBlowupFiberDim A I ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    push Not at hd0
    have hd_eq : d = 0 := Nat.lt_one_iff.mp hd0
    rw [hd_eq] at hdim
    have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by simpa using hdim.le)
    have hbot_max : (⊥ : Ideal A).IsMaximal :=
      Ideal.isMaximal_of_isPrime (⊥ : Ideal A)
    have hbot_eq : (⊥ : Ideal A) = I :=
      hbot_max.eq_of_le hI.ne_top bot_le
    exact hI0 hbot_eq.symm
  unfold maxBlowupFiberDim blowupFiberDim
  refine iSup₂_le fun m hm => ?_
  have : m.IsMaximal := hm
  refine iSup_le fun a => iSup_le fun haI => iSup_le fun ha0 => ?_
  by_cases hIm : I ≤ m
  · set B := blowupChart A I a
    have : Algebra.FiniteType k B := blowupChart_finiteType (k := k) I a
    have hdimB : ringKrullDim B = (d : ℕ) := by
      rw [ringKrullDim_eq_of_subalgebra_fractionRing (k := k) B, hdim]
    have haB_nz : algebraMap A B a ∈ nonZeroDivisors B := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h
      have h' : algebraMap A (FractionRing A) a = 0 := congr_arg Subtype.val h
      exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h'))
    have haB_mem : algebraMap A B a ∈ Ideal.map (algebraMap A B) m :=
      Ideal.mem_map_of_mem _ (hIm haI)
    have hle_span : Ideal.span {algebraMap A B a} ≤ Ideal.map (algebraMap A B) m :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haB_mem)
    have hquot_le : ringKrullDim (B ⧸ Ideal.map (algebraMap A B) m) ≤
        ringKrullDim (B ⧸ Ideal.span {algebraMap A B a}) :=
      ringKrullDim_le_of_surjective
        (Ideal.Quotient.factor hle_span) (Ideal.Quotient.factor_surjective hle_span)
    have hsucc : ringKrullDim (B ⧸ Ideal.span {algebraMap A B a}) + 1 ≤ ringKrullDim B :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor haB_nz
    have h1 : chartFiberDim A I m a + 1 ≤ (d : WithBot ℕ∞) := by
      calc chartFiberDim A I m a + 1
          ≤ ringKrullDim (B ⧸ Ideal.span {algebraMap A B a}) + 1 := add_le_add_left hquot_le 1
        _ ≤ ringKrullDim B := hsucc
        _ = (d : WithBot ℕ∞) := by simpa using hdimB
    cases hval : chartFiberDim A I m a with
    | bot => exact bot_le
    | coe v =>
      rw [hval] at h1
      have hv : v + 1 ≤ (d : ℕ∞) := by exact_mod_cast h1
      have hv_le : v ≤ ((d - 1 : ℕ) : ℕ∞) := by
        cases v with
        | top => simp at hv
        | coe n =>
          have hn : n + 1 ≤ d := by exact_mod_cast hv
          have : n ≤ d - 1 := by omega
          exact_mod_cast this
      exact WithBot.coe_le_coe.mpr hv_le
  · calc chartFiberDim A I m a
        ≤ (0 : WithBot ℕ∞) := chartFiberDim_le_zero_of_not_le I m haI ha0 hIm
      _ ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.zero_le (d - 1)

end GeneralBounds

/-! ### Section 3: Lifting homomorphisms to blow-up charts and Part (1b) sharpness -/

section ChartLift

lemma exists_blowupChart_hom {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    (I : Ideal A) (a : A) (ha0 : a ≠ 0) (σ : A →+* R) (hσa : σ a ≠ 0)
    (hdiv : ∀ b ∈ I, σ a ∣ σ b) :
    ∃ ψ : blowupChart A I a →+* R,
      (∀ r : A, ψ (algebraMap A (blowupChart A I a) r) = σ r) ∧
      (∀ (b : A) (hb : b ∈ I),
        σ a * ψ ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
          Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩ = σ b) := by
  have haF : algebraMap A (FractionRing A) a ≠ 0 := by
    intro h
    exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h))
  let HasVal (x : FractionRing A) (r : R) : Prop :=
    ∃ (n : ℕ) (c : A),
      x = algebraMap A (FractionRing A) c / (algebraMap A (FractionRing A) a) ^ n ∧
      σ c = (σ a) ^ n * r
  have huniq : ∀ x r₁ r₂, HasVal x r₁ → HasVal x r₂ → r₁ = r₂ := by
    rintro x r₁ r₂ ⟨n₁, c₁, hx₁, hσ₁⟩ ⟨n₂, c₂, hx₂, hσ₂⟩
    have heqF : algebraMap A (FractionRing A) c₁ / (algebraMap A (FractionRing A) a) ^ n₁ =
        algebraMap A (FractionRing A) c₂ / (algebraMap A (FractionRing A) a) ^ n₂ :=
      hx₁.symm.trans hx₂
    have hmulF : algebraMap A (FractionRing A) (c₁ * a ^ n₂) =
        algebraMap A (FractionRing A) (c₂ * a ^ n₁) := by
      simp only [map_mul, map_pow]
      have h1 : (algebraMap A (FractionRing A) a) ^ n₁ ≠ 0 := pow_ne_zero n₁ haF
      have h2 : (algebraMap A (FractionRing A) a) ^ n₂ ≠ 0 := pow_ne_zero n₂ haF
      exact (div_eq_div_iff h1 h2).mp heqF
    have hmulA : c₁ * a ^ n₂ = c₂ * a ^ n₁ :=
      IsFractionRing.injective A (FractionRing A) hmulF
    have hmulR : σ (c₁ * a ^ n₂) = σ (c₂ * a ^ n₁) := congr_arg σ hmulA
    simp only [map_mul, map_pow, hσ₁, hσ₂] at hmulR
    have hpow : (σ a) ^ (n₁ + n₂) * r₁ = (σ a) ^ (n₁ + n₂) * r₂ := by
      calc (σ a) ^ (n₁ + n₂) * r₁
          = (σ a) ^ n₁ * r₁ * (σ a) ^ n₂ := by rw [pow_add]; ring
        _ = (σ a) ^ n₂ * r₂ * (σ a) ^ n₁ := hmulR
        _ = (σ a) ^ (n₁ + n₂) * r₂ := by rw [pow_add]; ring
    exact mul_left_cancel₀ (pow_ne_zero (n₁ + n₂) hσa) hpow
  have hex : ∀ x ∈ blowupChart A I a, ∃ r : R, HasVal x r := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨b, hbI, rfl⟩ := hw
      obtain ⟨r, hr⟩ := hdiv b hbI
      exact ⟨r, 1, b, by simp, by simpa using hr⟩
    | algebraMap c =>
      exact ⟨σ c, 0, c, by simp, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨r₁, n₁, c₁, hx₁, hσ₁⟩ := ih₁
      obtain ⟨r₂, n₂, c₂, hx₂, hσ₂⟩ := ih₂
      refine ⟨r₁ + r₂, n₁ + n₂, c₁ * a ^ n₂ + c₂ * a ^ n₁, ?_, ?_⟩
      · rw [hx₁, hx₂, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
        have h1 : (algebraMap A (FractionRing A) a) ^ n₁ ≠ 0 := pow_ne_zero n₁ haF
        have h2 : (algebraMap A (FractionRing A) a) ^ n₂ ≠ 0 := pow_ne_zero n₂ haF
        field_simp [h1, h2]
      · simp only [map_add, map_mul, map_pow, hσ₁, hσ₂, pow_add]
        ring
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨r₁, n₁, c₁, hx₁, hσ₁⟩ := ih₁
      obtain ⟨r₂, n₂, c₂, hx₂, hσ₂⟩ := ih₂
      refine ⟨r₁ * r₂, n₁ + n₂, c₁ * c₂, ?_, ?_⟩
      · rw [hx₁, hx₂, map_mul, pow_add, div_mul_div_comm]
      · simp only [map_mul, hσ₁, hσ₂, pow_add]
        ring
  choose f hf using fun x : blowupChart A I a => hex x.1 x.2
  let ψ : blowupChart A I a →+* R :=
    { toFun := f
      map_one' := huniq 1 (f 1) 1 (hf 1) ⟨0, 1, by simp, by simp⟩
      map_mul' := fun x y => by
        obtain ⟨n₁, c₁, hx₁, hσ₁⟩ := hf x
        obtain ⟨n₂, c₂, hx₂, hσ₂⟩ := hf y
        refine huniq (x.1 * y.1) (f (x * y)) (f x * f y) (hf (x * y)) ⟨n₁ + n₂, c₁ * c₂, ?_, ?_⟩
        · rw [hx₁, hx₂, map_mul, pow_add, div_mul_div_comm]
        · simp only [map_mul, hσ₁, hσ₂, pow_add]; ring
      map_zero' := huniq 0 (f 0) 0 (hf 0) ⟨0, 0, by simp, by simp⟩
      map_add' := fun x y => by
        obtain ⟨n₁, c₁, hx₁, hσ₁⟩ := hf x
        obtain ⟨n₂, c₂, hx₂, hσ₂⟩ := hf y
        refine huniq (x.1 + y.1) (f (x + y)) (f x + f y) (hf (x + y))
          ⟨n₁ + n₂, c₁ * a ^ n₂ + c₂ * a ^ n₁, ?_, ?_⟩
        · rw [hx₁, hx₂, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
          have h1 : (algebraMap A (FractionRing A) a) ^ n₁ ≠ 0 := pow_ne_zero n₁ haF
          have h2 : (algebraMap A (FractionRing A) a) ^ n₂ ≠ 0 := pow_ne_zero n₂ haF
          field_simp [h1, h2]
        · simp only [map_add, map_mul, map_pow, hσ₁, hσ₂, pow_add]; ring }
  refine ⟨ψ, ?_, ?_⟩
  · intro r
    exact huniq (algebraMap A (FractionRing A) r) (f (algebraMap A _ r)) (σ r)
      (hf (algebraMap A _ r)) ⟨0, r, by simp, by simp⟩
  · intro b hb
    obtain ⟨r, hr⟩ := hdiv b hb
    have hval : f ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
        Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩ = r :=
      huniq _ _ r (hf _) ⟨1, b, by simp, by simpa using hr⟩
    change σ a * f _ = σ b
    rw [hval]
    exact hr.symm

lemma chartFiberDim_ge_of_surjective_hom {A R : Type*} [CommRing A] [IsDomain A] [CommRing R]
    (I m : Ideal A) (a : A) (ψ : blowupChart A I a →+* R) (hsurj : Function.Surjective ψ)
    (hkill : ∀ x ∈ m, ψ (algebraMap A (blowupChart A I a) x) = 0) :
    ringKrullDim R ≤ chartFiberDim A I m a := by
  let B := blowupChart A I a
  let J := Ideal.map (algebraMap A B) m
  have hle : J ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact RingHom.mem_ker.mpr (hkill x hx)
  let ψ' : B ⧸ J →+* R := Ideal.Quotient.lift J ψ fun x hx => hle hx
  have hsurj' : Function.Surjective ψ' := fun r => by
    obtain ⟨b, rfl⟩ := hsurj r
    exact ⟨Ideal.Quotient.mk J b, Ideal.Quotient.lift_mk J ψ _⟩
  exact ringKrullDim_le_of_surjective ψ' hsurj'

lemma ker_aeval_zero_eq_span_X (k : Type*) [Field k] (ι : Type*) :
    RingHom.ker (MvPolynomial.aeval (fun _ : ι => (0 : k))).toRingHom =
      Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)) := by
  set ev0 : MvPolynomial ι k →ₐ[k] k := MvPolynomial.aeval (fun _ : ι => (0 : k))
  set I : Ideal (MvPolynomial ι k) := Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι k))
  have hsub : ∀ p : MvPolynomial ι k, p - MvPolynomial.C (ev0 p) ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : ev0 (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
      rw [this, sub_self]
      exact I.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add]
      have h : (p + q) - (MvPolynomial.C (ev0 p) + MvPolynomial.C (ev0 q)) =
          (p - MvPolynomial.C (ev0 p)) + (q - MvPolynomial.C (ev0 q)) := by ring
      rw [h]
      exact I.add_mem hp hq
    | mul_X p i _ =>
      have : ev0 (p * MvPolynomial.X i) = 0 := by simp [ev0]
      rw [this, map_zero, sub_zero]
      exact I.mul_mem_left p (Ideal.subset_span ⟨i, rfl⟩)
  apply le_antisymm
  · intro p hp
    have h0 : ev0 p = 0 := hp
    have hmem := hsub p
    rw [h0, map_zero, sub_zero] at hmem
    exact hmem
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ev0 (MvPolynomial.X i) = 0
    simp [ev0]

lemma mvPoly_X_ne_zero {k σ : Type*} [Field k] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ k) ≠ 0 := by
  classical
  intro h
  have hc := congr_arg (MvPolynomial.coeff (Finsupp.single i 1)) h
  rw [MvPolynomial.coeff_X, if_pos rfl, MvPolynomial.coeff_zero] at hc
  exact one_ne_zero hc

set_option maxHeartbeats 1600000 in
lemma origin_chart (k : Type) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    let A := MvPolynomial (Fin d) k
    let I : Ideal A := Ideal.span (Set.range (MvPolynomial.X : Fin d → A))
    let B := blowupChart A I (MvPolynomial.X (⟨0, hd⟩ : Fin d))
    I.IsMaximal ∧ I.height = (d : ℕ) ∧
      Nonempty ((B ⧸ Ideal.map (algebraMap A B) I) ≃+* MvPolynomial (Fin (d - 1)) k) := by
  classical
  let I : Ideal (MvPolynomial (Fin d) k) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k))
  have hdimA : ringKrullDim (MvPolynomial (Fin d) k) = (d : ℕ) := by
    rw [ringKrullDim_mvPolynomial_field k (Fin d), Nat.card_fin]
  let ev0 : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval (fun _ : Fin d => (0 : k))
  have hI_eq_ker : I = RingHom.ker ev0.toRingHom := (ker_aeval_zero_eq_span_X k (Fin d)).symm
  have hev0_surj : Function.Surjective ev0.toRingHom := fun c =>
    ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ c⟩
  have hI_max : I.IsMaximal := by
    rw [hI_eq_ker]
    exact RingHom.ker_isMaximal_of_surjective ev0.toRingHom hev0_surj
  have hI_prime : I.IsPrime := hI_max.isPrime
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    let i0 : Fin d := ⟨0, hd⟩
    have hX0 : (MvPolynomial.X i0 : MvPolynomial (Fin d) k) ∈ I := Ideal.subset_span ⟨i0, rfl⟩
    rw [hbot, Ideal.mem_bot] at hX0
    exact mvPoly_X_ne_zero i0 hX0
  have hht_le : I.height ≤ (d : ℕ∞) := by
    have h := @Ideal.height_le_ringKrullDim_of_isPrime (MvPolynomial (Fin d) k) _ I hI_prime
    rw [hdimA] at h
    exact_mod_cast h
  have hht_ge : (d : ℕ∞) ≤ I.height := by
    let ρ (j : Fin (d + 1)) : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
      MvPolynomial.aeval (fun i : Fin d => if i.1 < j.1 then (0 : MvPolynomial (Fin d) k) else MvPolynomial.X i)
    let P (j : Fin (d + 1)) : Ideal (MvPolynomial (Fin d) k) := RingHom.ker (ρ j).toRingHom
    have hP_prime : ∀ j, (P j).IsPrime := fun j =>
      RingHom.ker_isPrime (ρ j).toRingHom
    have hρ_comp : ∀ (j : Fin d), (ρ j.succ).comp (ρ j.castSucc) = ρ j.succ := by
      intro j
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, ρ, MvPolynomial.aeval_X, Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.1 < j.1
      · have hi' : i.1 < j.1 + 1 := Nat.lt_succ_of_lt hi
        rw [if_pos hi, map_zero, if_pos hi']
      · rw [if_neg hi, MvPolynomial.aeval_X]
    have hstep : ∀ j : Fin d, P j.castSucc < P j.succ := by
      intro j
      refine lt_of_le_of_ne ?_ ?_
      · intro p hp
        change ρ j.succ p = 0
        rw [← hρ_comp j, AlgHom.comp_apply]
        have hp' : ρ j.castSucc p = 0 := hp
        rw [hp', map_zero]
      · intro heq
        have hmem : (MvPolynomial.X j : MvPolynomial (Fin d) k) ∈ P j.succ := by
          change ρ j.succ (MvPolynomial.X j) = 0
          simp only [ρ, MvPolynomial.aeval_X, Fin.val_succ, Nat.lt_succ_self, ↓reduceIte]
        rw [← heq] at hmem
        have hval : ρ j.castSucc (MvPolynomial.X j) = MvPolynomial.X j := by
          simp only [ρ, MvPolynomial.aeval_X, Fin.val_castSucc, lt_irrefl, ↓reduceIte]
        have h0 : (MvPolynomial.X j : MvPolynomial (Fin d) k) = 0 := hval.symm.trans hmem
        exact mvPoly_X_ne_zero j h0
    have hlast : P (Fin.last d) ≤ I := by
      intro p hp
      rw [hI_eq_ker]
      have hcomp : ρ (Fin.last d) = (Algebra.ofId k (MvPolynomial (Fin d) k)).comp ev0 := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, ρ, ev0, MvPolynomial.aeval_X, Fin.val_last, i.2, ↓reduceIte,
          map_zero]
      have hp' : (MvPolynomial.C (ev0 p) : MvPolynomial (Fin d) k) = 0 := by
        change ρ (Fin.last d) p = 0 at hp
        rw [hcomp, AlgHom.comp_apply] at hp
        exact hp
      exact MvPolynomial.C_injective (Fin d) k (by simpa using hp')
    let s : LTSeries (PrimeSpectrum (MvPolynomial (Fin d) k)) :=
      { length := d
        toFun := fun j => ⟨P j, hP_prime j⟩
        step := hstep }
    exact height_ge_of_ltSeries I s hlast
  have hht : I.height = (d : ℕ) := le_antisymm hht_le hht_ge
  refine ⟨hI_max, hht, ?_⟩
  · let i0 : Fin d := ⟨0, hd⟩
    let a : MvPolynomial (Fin d) k := MvPolynomial.X i0
    have haI : a ∈ I := Ideal.subset_span ⟨i0, rfl⟩
    have ha0 : a ≠ 0 := mvPoly_X_ne_zero i0
    let σ : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
      MvPolynomial.aeval (fun i : Fin d => if i = i0 then a else a * MvPolynomial.X i)
    have hσa : σ a = a := by
      simp only [σ, a, MvPolynomial.aeval_X, ↓reduceIte]
    have hdiv : ∀ b ∈ I, σ.toRingHom a ∣ σ.toRingHom b := by
      intro b hb
      change σ a ∣ σ b
      rw [hσa]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨i, rfl⟩
        by_cases hi : i = i0
        · subst hi
          simp only [σ, MvPolynomial.aeval_X, ↓reduceIte]
          exact dvd_refl _
        · simp only [σ, MvPolynomial.aeval_X, hi, ↓reduceIte]
          exact dvd_mul_right a _
      · rw [map_zero]; exact dvd_zero _
      · intro x y _ _ hx hy
        rw [map_add]
        exact dvd_add hx hy
      · intro r x _ hx
        rw [smul_eq_mul, map_mul]
        exact dvd_mul_of_dvd_right hx _
    obtain ⟨ψ, hψA, hψfrac⟩ :=
      exists_blowupChart_hom I a ha0 σ.toRingHom (by change σ a ≠ 0; rw [hσa]; exact ha0) hdiv
    let ι := { i : Fin d // i ≠ i0 }
    let π : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial ι k :=
      MvPolynomial.aeval (fun i : Fin d => if h : i = i0 then 0 else MvPolynomial.X ⟨i, h⟩)
    let χ : blowupChart (MvPolynomial (Fin d) k) I a →+* MvPolynomial ι k := π.toRingHom.comp ψ
    have hkill : ∀ x ∈ I, χ (algebraMap (MvPolynomial (Fin d) k) (blowupChart (MvPolynomial (Fin d) k) I a) x) = 0 := by
      intro x hx
      change π (ψ (algebraMap (MvPolynomial (Fin d) k) _ x)) = 0
      rw [hψA]
      obtain ⟨q, hq⟩ := hdiv x hx
      change π (σ x) = 0
      change σ x = σ a * q at hq
      rw [hq, hσa, map_mul]
      have hπa : π a = 0 := by simp only [π, a, MvPolynomial.aeval_X, ↓reduceDIte]
      rw [hπa, zero_mul]
    have hsurj : Function.Surjective χ := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨algebraMap (MvPolynomial (Fin d) k) _ (MvPolynomial.C c), ?_⟩
        change π (ψ (algebraMap (MvPolynomial (Fin d) k) _ (MvPolynomial.C c))) = MvPolynomial.C c
        rw [hψA]
        change π (σ (MvPolynomial.C c)) = MvPolynomial.C c
        simp only [σ, π, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      | add p₁ p₂ ih₁ ih₂ =>
        obtain ⟨b₁, hb₁⟩ := ih₁
        obtain ⟨b₂, hb₂⟩ := ih₂
        exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂]⟩
      | mul_X p₁ j ih =>
        obtain ⟨b₁, hb₁⟩ := ih
        have hjI : (MvPolynomial.X j.1 : MvPolynomial (Fin d) k) ∈ I := Ideal.subset_span ⟨j.1, rfl⟩
        let xj : blowupChart (MvPolynomial (Fin d) k) I a :=
          ⟨algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.X j.1) /
            algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) a,
            Algebra.subset_adjoin ⟨MvPolynomial.X j.1, hjI, rfl⟩⟩
        have hψxj : ψ xj = MvPolynomial.X j.1 := by
          have h1 := hψfrac (MvPolynomial.X j.1) hjI
          change σ a * ψ xj = σ (MvPolynomial.X j.1) at h1
          rw [hσa] at h1
          have hσj : σ (MvPolynomial.X j.1) = a * MvPolynomial.X j.1 := by
            simp only [σ, MvPolynomial.aeval_X, j.2, ↓reduceIte]
          rw [hσj] at h1
          exact mul_left_cancel₀ ha0 h1
        refine ⟨b₁ * xj, ?_⟩
        rw [map_mul, hb₁]
        congr 1
        change π (ψ xj) = MvPolynomial.X j
        rw [hψxj]
        simp only [π, MvPolynomial.aeval_X, j.2, ↓reduceDIte, Subtype.coe_eta]
    let A := MvPolynomial (Fin d) k
    let B := blowupChart A I a
    let J := Ideal.map (algebraMap A B) I
    let q := Ideal.Quotient.mk J
    let u := algebraMap A B
    let ratio (x : A) (hx : x ∈ I) : B :=
      ⟨algebraMap A (FractionRing A) x / algebraMap A (FractionRing A) a,
        Algebra.subset_adjoin ⟨x, hx, rfl⟩⟩
    let coord (i : Fin d) : B := ratio (MvPolynomial.X i) (Ideal.subset_span ⟨i,rfl⟩)
    let inv := MvPolynomial.eval₂Hom ((q.comp u).comp MvPolynomial.C) (fun i : ι => q (coord i.val))
    have base (x : A) : inv (χ (u x)) = q (u x) := by
      induction x using MvPolynomial.induction_on with
      | C c =>
        have hc : χ (u (MvPolynomial.C c)) = MvPolynomial.C c := by
          change π (ψ (algebraMap (MvPolynomial (Fin d) k) _ (MvPolynomial.C c))) = MvPolynomial.C c
          rw [hψA]
          change π (σ (MvPolynomial.C c)) = MvPolynomial.C c
          simp only [σ, π, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [hc]
        simp [inv]
      | add x y hx hy => simp only [map_add, hx, hy]
      | mul_X x i hx =>
        have hi : (MvPolynomial.X i : A) ∈ I := Ideal.subset_span ⟨i, rfl⟩
        have hq : q (u (MvPolynomial.X i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hi)
        rw [map_mul, map_mul, show χ (u (MvPolynomial.X i)) = 0 from hkill _ hi,
          mul_zero, map_zero, map_mul, hq, mul_zero]
    have gen (x : A) (hx : x ∈ I) : inv (χ (ratio x hx)) = q (ratio x hx) := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        change inv (χ (coord i)) = q (coord i)
        by_cases hi : i = i0
        · subst i
          have h : coord i0 = 1 := by
            apply Subtype.ext
            change algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) a = 1
            apply div_self
            intro he
            exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using he))
          rw [h, map_one, map_one, map_one]
        have hj : ψ (coord i) = MvPolynomial.X i := by
          have h := hψfrac (MvPolynomial.X i) (Ideal.subset_span ⟨i,rfl⟩)
          change σ a * ψ (coord i) = σ (MvPolynomial.X i) at h
          rw [hσa] at h
          apply mul_left_cancel₀ ha0
          simpa only [σ, MvPolynomial.aeval_X, hi, ↓reduceIte] using h
        change inv (π (ψ (coord i))) = _
        rw [hj]
        simp [π,hi,inv]
      | zero =>
        have h : ratio 0 (I.zero_mem) = 0 := by apply Subtype.ext; simp [ratio]
        rw [h,map_zero,map_zero,map_zero]
      | add x y hx hy ix iy =>
        have h : ratio (x+y) (I.add_mem hx hy) = ratio x hx + ratio y hy := by
          apply Subtype.ext
          simp [ratio,add_div]
        rw [h,map_add,map_add,map_add,ix,iy]
      | smul r x hx ix =>
        have h : ratio (r • x) (I.smul_mem r hx) = u r * ratio x hx := by
          apply Subtype.ext
          change algebraMap A (FractionRing A) (r*x) / _ = algebraMap A (FractionRing A) r * (_ / _)
          rw [map_mul,mul_div_assoc]
        rw [h,map_mul,map_mul,map_mul,base,ix]
    have ident (b : B) : inv (χ b) = q b := by
      obtain ⟨x,hx⟩ := b
      induction hx using Algebra.adjoin_induction with
      | mem w hw => obtain ⟨z,hz,rfl⟩ := hw; exact gen z hz
      | algebraMap r => exact base r
      | add x y hx hy ix iy =>
        change inv (χ ((⟨x,hx⟩ : B) + ⟨y,hy⟩)) = q ((⟨x,hx⟩ : B) + ⟨y,hy⟩)
        rw [map_add, map_add, map_add, ix, iy]
      | mul x y hx hy ix iy =>
        change inv (χ ((⟨x,hx⟩ : B) * ⟨y,hy⟩)) = q ((⟨x,hx⟩ : B) * ⟨y,hy⟩)
        rw [map_mul, map_mul, map_mul, ix, iy]
    have hle : J ≤ RingHom.ker χ := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => RingHom.mem_ker.mpr (hkill x hx)
    let f := Ideal.Quotient.lift J χ (fun _ hx => hle hx)
    have hinj : Function.Injective f := by
      intro x y he
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (ident b).symm.trans ((congrArg inv he).trans (ident c))
    have hout : Function.Surjective f := by
      intro x
      obtain ⟨b,rfl⟩ := hsurj x
      exact ⟨q b,rfl⟩
    have hc : Fintype.card ι = d - 1 := by
      have h : Fintype.card {i : Fin d // i = i0} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl,h,Fintype.card_fin]
    exact ⟨(RingEquiv.ofBijective f ⟨hinj,hout⟩).trans
      (MvPolynomial.renameEquiv k ((Fintype.equivFin ι).trans (finCongr hc))).toRingEquiv⟩

end ChartLift
end OMA.P_mo_325174

open OMA.S_mo_325174 OMA.P_mo_325174

theorem OMA.solution : OMA.R_mo_325174_R1.H2 := by
  intro k _
  refine ⟨?_, origin_chart k⟩
  intro A _ _ _ _ I m hp hm _ a ha hn
  obtain ⟨d,hd,_⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := A)
  have hnI : I ≠ ⊥ := fun h => hn (Ideal.mem_bot.mp (h ▸ ha))
  have hdpos : 1 ≤ d := by
    by_contra! h
    have h0 : d = 0 := by omega
    rw [h0] at hd
    have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by simpa using hd.le)
    exact hnI ((Ideal.isMaximal_of_isPrime (⊥ : Ideal A)).eq_of_le hp.ne_top bot_le).symm
  have hb : chartFiberDim A I m a ≤ maxBlowupFiberDim A I :=
    le_iSup_of_le m (le_iSup_of_le hm (le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le hn le_rfl))))
  apply lt_of_le_of_lt (hb.trans (part1a_main (k := k) d hd I hp hnI))
  rw [hd, ← WithBot.coe_natCast, ← WithBot.coe_natCast, WithBot.coe_lt_coe, ENat.natCast_lt_natCast]
  omega
