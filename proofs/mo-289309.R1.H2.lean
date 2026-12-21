import OMAReductions.R_mo_289309_R1
import Mathlib

-- From @pankajarm’s proof of mo-289309, PR #276786, part 3.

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

lemma cyc_mem {y w : A} (hw : w ∈ cyclicRightIdeal A y) : ∃ a : A, y * a = w := by
  rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
  exact ⟨r.unop, rfl⟩

lemma y_mem (y : A) : y ∈ cyclicRightIdeal A y := Submodule.mem_span_singleton_self y

def cycEval (y : A) : (cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A) →ₗ[A] doubleAnnihilatorIdeal A y where
  toFun f := ⟨f ⟨y, y_mem y⟩, fun b hb => by
      have h1 : (MulOpposite.op b • (⟨y, y_mem y⟩ : cyclicRightIdeal A y)) = 0 := by
        apply Subtype.ext; exact hb
      have h2 := f.map_smul (MulOpposite.op b) ⟨y, y_mem y⟩
      rw [h1, map_zero] at h2
      exact h2.symm⟩
  map_add' f g := rfl
  map_smul' c f := rfl

lemma key {y c : A} (hc : c ∈ doubleAnnihilatorIdeal A y) {a a' : A} (h : y * a = y * a') :
    c * a = c * a' := by
  have : y * (a - a') = 0 := by rw [mul_sub, h, sub_self]
  have := hc _ this
  rw [mul_sub, sub_eq_zero] at this; exact this

noncomputable def cycInv (y : A) (c : doubleAnnihilatorIdeal A y) :
    cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A where
  toFun w := c.1 * Classical.choose (cyc_mem w.2)
  map_add' w1 w2 := by
    have h1 := Classical.choose_spec (cyc_mem w1.2)
    have h2 := Classical.choose_spec (cyc_mem w2.2)
    have h3 := Classical.choose_spec (cyc_mem (w1 + w2).2)
    rw [← mul_add]
    apply key c.2
    rw [h3, mul_add, h1, h2]; rfl
  map_smul' r w := by
    have h1 := Classical.choose_spec (cyc_mem w.2)
    have h3 := Classical.choose_spec (cyc_mem (r • w).2)
    change _ = c.1 * Classical.choose (cyc_mem w.2) * r.unop
    rw [mul_assoc]
    apply key c.2
    rw [h3, ← mul_assoc, h1]; rfl

noncomputable def cycEquiv (y : A) :
    (cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] doubleAnnihilatorIdeal A y :=
  LinearEquiv.ofBijective (cycEval y) ⟨by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf' : f ⟨y, y_mem y⟩ = 0 := congrArg Subtype.val hf
    ext ⟨w, hw⟩
    obtain ⟨a, rfl⟩ := cyc_mem hw
    have : (⟨y * a, hw⟩ : cyclicRightIdeal A y) = MulOpposite.op a • ⟨y, y_mem y⟩ := rfl
    rw [this, f.map_smul, hf']
    simp, by
    intro c
    refine ⟨cycInv y c, ?_⟩
    apply Subtype.ext
    change c.1 * _ = c.1
    have h1 := Classical.choose_spec (cyc_mem (y_mem y))
    conv_rhs => rw [← mul_one c.1]
    apply key c.2
    rw [h1, mul_one]⟩

end General

theorem part3 : ∀ (A : Type) [Ring A] [IsLocalRing A] (n : ℕ) (y : Fin n → A),
      Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
        ((i : Fin n) → cyclicRightIdeal A (y i))) →
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        ((i : Fin n) → doubleAnnihilatorIdeal A (y i))) := by
  intro A _ _ n y ⟨e⟩
  exact ⟨ddEquiv.trans ((LinearEquiv.congrLeft A A e).trans
    ((LinearMap.lsum Aᵐᵒᵖ (fun i => cyclicRightIdeal A (y i)) A).symm.trans
      (LinearEquiv.piCongrRight fun i => cycEquiv (y i))))⟩

end OMA.P289309

theorem OMA.solution : OMA.R_mo_289309_R1.H2 := OMA.P289309.part3
