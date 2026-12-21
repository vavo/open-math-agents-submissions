import OMAReductions.R_mo_289309_R1
import Mathlib

-- From @pankajarm’s proof of mo-289309, PR #276786, part 4.

open OMA.S_mo_289309

namespace OMA.P289309

section General

variable {A : Type} [Ring A] [IsLocalRing A]

lemma mem_J {a : A} : a ∈ nonunitsIdeal A ↔ ¬ IsUnit a := Iff.rfl

lemma mem_Jr {a : A} : a ∈ nonunitsRightIdeal A ↔ ¬ IsUnit a := Iff.rfl

def dualEquiv : LeftDual A (SimpleLeftModule A) ≃ₗ[Aᵐᵒᵖ]
    rightAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
      have h0 : (a • Submodule.Quotient.mk (1:A) : SimpleLeftModule A) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
        exact ha
      rw [← smul_eq_mul, ← f.map_smul, h0, map_zero]⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun x := (nonunitsIdeal A).liftQ (LinearMap.toSpanSingleton A A x.1) (fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]; exact x.2 a ha)
  left_inv f := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext_ring
    simp
  right_inv x := by
    apply Subtype.ext
    simp

def ddEquiv : DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
    (rightAnnihilator A (nonunitsIdeal A : Set A) →ₗ[Aᵐᵒᵖ] A) :=
  LinearEquiv.congrLeft A A dualEquiv

noncomputable def quotEquiv : (A ⧸ nonunitsRightIdeal A →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A]
    leftAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
      have h0 : (MulOpposite.op a • Submodule.Quotient.mk (1:A) : A ⧸ nonunitsRightIdeal A) = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change 1 * a ∈ _
        rw [one_mul]; exact ha
      have := f.map_smul (MulOpposite.op a) (Submodule.Quotient.mk 1)
      rw [h0, map_zero] at this; exact this.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := (nonunitsRightIdeal A).liftQ (LinearMap.mulLeft Aᵐᵒᵖ c.1) (fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]; exact c.2 a ha)
  left_inv f := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.mulLeft_apply]
    have : (Submodule.Quotient.mk a : A ⧸ nonunitsRightIdeal A) =
        MulOpposite.op a • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul]; congr 1; change a = 1 * a; rw [one_mul]
    rw [this, f.map_smul]; rfl
  right_inv c := Subtype.ext (by simp)

lemma indec_of_equiv {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (h : IsIndecomposableModule A M) : IsIndecomposableModule A N := by
  haveI := h.1
  refine ⟨e.injective.nontrivial, ?_⟩
  intro N1 N2 hc
  let o := Submodule.orderIsoMapComap e
  rcases h.2 (o.symm N1) (o.symm N2) (o.symm.isCompl hc) with h1 | h1
  · left; rw [← o.apply_symm_apply N1, h1, map_bot]
  · right; rw [← o.apply_symm_apply N2, h1, map_bot]

lemma not_indec_pi {L : Type*} [AddCommGroup L] [Module A L] [Nontrivial L] (t : ℕ)
    (ht : 2 ≤ t) : ¬ IsIndecomposableModule A (Fin t → L) := by
  rintro ⟨_, h⟩
  obtain ⟨l, hl⟩ := exists_ne (0 : L)
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let M1 := LinearMap.ker (LinearMap.proj (R := A) (φ := fun _ : Fin t => L) i0)
  let M2 := LinearMap.range (LinearMap.single A (fun _ : Fin t => L) i0)
  have hc : IsCompl M1 M2 := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp h2
      have : v = 0 := by simpa [M1] using h1
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - Pi.single i0 (x i0), ?_, Pi.single i0 (x i0), ⟨x i0, rfl⟩, by abel⟩
      simp [M1]
  rcases h M1 M2 hc with h1 | h1
  · have hm : (Pi.single i1 l : Fin t → L) ∈ M1 := by
      simp [M1, Pi.single_apply, h01.symm]
    rw [h1, Submodule.mem_bot] at hm
    exact hl (by simpa using congrFun hm i1)
  · have hm : (Pi.single i0 l : Fin t → L) ∈ M2 := ⟨l, rfl⟩
    rw [h1, Submodule.mem_bot] at hm
    exact hl (by simpa using congrFun hm i0)

end General

theorem part4 : ∀ (A : Type) [Ring A] [IsLocalRing A] (t : ℕ),
      Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
        (Fin t → (A ⧸ nonunitsRightIdeal A))) →
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A))) ∧
      (2 ≤ t → Nontrivial (leftAnnihilator A (nonunitsIdeal A : Set A)) →
        ¬ IsIndecomposableModule A (DoubleDual A (SimpleLeftModule A))) := by
  intro A _ _ t ⟨e⟩
  let E : DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
      (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A)) :=
    ddEquiv.trans ((LinearEquiv.congrLeft A A e).trans
      ((LinearMap.lsum Aᵐᵒᵖ (fun _ : Fin t => A ⧸ nonunitsRightIdeal A) A).symm.trans
        (LinearEquiv.piCongrRight fun _ => quotEquiv)))
  refine ⟨⟨E⟩, fun ht hn hi => ?_⟩
  exact not_indec_pi t ht (indec_of_equiv E hi)


end OMA.P289309

theorem OMA.solution : OMA.R_mo_289309_R1.H3 := OMA.P289309.part4
