import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
open Polynomial Equiv Finset
namespace Width
variable {R : Type} [CommRing R] [IsDomain R]
abbrev I := Fin 4

omit [IsDomain R] in
lemma cost (M : Matrix I I R[X]) (p : I → ℤ)
    (h : ∀ i j, i ≠ j → 2*(M i j).natDegree + p i - p j < 2*(M i i).natDegree)
    (σ : Perm I) (ne : σ ≠ 1) :
    ∑ i, (M (σ i) i).natDegree < ∑ i, (M i i).natDegree := by
  obtain ⟨k,hk⟩ : ∃ k, σ k ≠ k := by
    by_contra! hn
    exact ne (Equiv.ext hn)
  have lt : (∑ i, (2*((M (σ i) i).natDegree : ℤ) + p (σ i) - p i)) <
      ∑ i, 2*((M (σ i) (σ i)).natDegree : ℤ) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : σ i = i
      · simp [hi]
      · exact (h _ _ hi).le
    · exact ⟨k,mem_univ _,h _ _ hk⟩
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp σ p, add_sub_cancel_right,
    Equiv.sum_comp σ (fun i => 2*((M i i).natDegree : ℤ)), ← mul_sum, ← mul_sum] at lt
  exact_mod_cast (lt_of_mul_lt_mul_left lt (by decide : (0 : ℤ) ≤ 2))

theorem sharp (M : Matrix I I R[X]) (p : I → ℤ)
    (h : ∀ i j, i ≠ j → 2*(M i j).natDegree + p i - p j < 2*(M i i).natDegree)
    (nz : ∀ i, M i i ≠ 0) (pos : 0 < ∑ i, (M i i).natDegree) :
    M.det.natDegree = ∑ i, (M i i).natDegree := by
  let T := fun σ : Perm I => Perm.sign σ • ∏ i, M (σ i) i
  have bound : (∑ σ ∈ univ.erase (1 : Perm I), T σ).natDegree ≤
      (∑ i, (M i i).natDegree) - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro σ hσ
    have le := Nat.le_sub_one_of_lt (cost M p h σ (mem_erase.mp hσ).1)
    have pr := (natDegree_prod_le univ (fun i => M (σ i) i)).trans le
    unfold T
    rcases Int.units_eq_one_or (Perm.sign σ) with e|e <;> simpa [e, Units.smul_def]
  rw [Matrix.det_apply]
  change (∑ σ, T σ).natDegree = _
  rw [← add_sum_erase _ T (mem_univ 1)]
  have eq : (T 1).natDegree = ∑ i, (M i i).natDegree := by
    simp only [T, map_one, one_smul, Perm.one_apply]
    exact natDegree_prod _ _ (fun i _ => nz i)
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),eq]

def front (i : I) : Prop := i.val < 2
instance (i : I) : Decidable (front i) := inferInstanceAs (Decidable (i.val < 2))

theorem blocks (M : Matrix I I R[X]) (a b c d : ℕ)
    (diag : ∀ i, (M i i).natDegree = if front i then a else d)
    (nz : ∀ i, M i i ≠ 0)
    (other : ∀ i j, i ≠ j →
      if front i then
        if front j then (M i j).natDegree < a else (M i j).natDegree ≤ b
      else
        if front j then (M i j).natDegree ≤ c else (M i j).natDegree < d)
    (gt : b+c < a+d) :
    M.det.natDegree = 2*(a+d) := by
  let p : I → ℤ := fun i => if front i then (a:ℤ)-b+c-d else 0
  have tot : ∑ i, (M i i).natDegree = 2*(a+d) := by
    simp only [diag, Fin.sum_univ_succ]
    simp [front]
    omega
  refine (sharp M p ?_ nz (by omega)).trans tot
  intro i j ne
  have e := other i j ne
  rw [diag]
  by_cases hi : front i <;> by_cases hj : front j <;>
    simp only [p, hi, hj, if_true, if_false] at e ⊢ <;> omega

theorem obstruction (M : Matrix I I R[X]) (a b c d t u v : ℕ)
    (diag : ∀ i, (M i i).natDegree = if front i then a else d)
    (nz : ∀ i, M i i ≠ 0)
    (other : ∀ i j, i ≠ j →
      if front i then
        if front j then (M i j).natDegree < a else (M i j).natDegree ≤ b
      else
        if front j then (M i j).natDegree ≤ c else (M i j).natDegree < d)
    (shift₁ : a+d = 2*t+u) (shift₂ : b+c = 2*t+v)
    (unitDegree : M.det.natDegree = 4*t) : u ≤ v := by
  by_contra! hn
  have := blocks M a b c d diag nz other (by omega)
  omega
#print axioms obstruction
end Width
