import Potential
namespace Cross
open Finset
variable {α ι : Type} [DecidableEq α]
variable (I : Finset ι) (F : ι → Finset α) (w : ι → ℚ)

theorem local_total (U : Finset α) (x : α) :
    ∑ y ∈ U, shared I F w x y =
      ∑ i ∈ I, if x ∈ F i then ((U ∩ F i).card : ℚ)*w i else 0 := by
  unfold shared
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases a : x ∈ F i
  · simp only [a,true_and,if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  · simp [a]

theorem average_bound {U : Finset α} {x : α} {z : ℚ}
    (red : ι → Bool) (good : 2 < z)
    (maximal : ∀ y ∈ U, load I F w y ≤ load I F w x)
    (no_drop : ∀ y ∈ U,
      (∑ i ∈ I, w i) ≤ trial I F w red z x y ∧
      (∑ i ∈ I, w i) ≤ trial I F w red z y x) :
    (z-1)*(∑ i ∈ I, if x ∈ F i then ((U ∩ F i).card : ℚ)*w i else 0) ≤
      (U.card : ℚ)*((z-2)*load I F w x) := by
  rw [← local_total, mul_sum, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  obtain ⟨a,b⟩ := no_drop y hy
  have bound := sparse I F w red z x y a b
  have aux := mul_le_mul_of_nonneg_left (maximal y hy) (sub_nonneg.mpr good.le)
  linarith only [bound,aux]

#print axioms local_total
#print axioms average_bound
end Cross
