import Complete
open Finset
namespace Mass
theorem tilted {s : Finset ℤ} {m : ℕ} {H : ℤ}
    (len : s.card = 2*m) (large : 4*(H+1) < m)
    (land : 3*(m:ℤ) ≤ 2 * ∑ z ∈ s, z)
    (pos : 8*(∑ z ∈ s, max z 0) ≤ 4*((m:ℤ)+1)*(m+2) + m) :
    H + ((m+1:ℕ):ℤ) * (((m+1:ℕ):ℤ)-1) <
      ((m+1:ℕ):ℤ) + ∑ z ∈ s, (((m+1:ℕ):ℤ) - |z|) := by
  have mass : (∑ z ∈ s, |z|) = 2 * (∑ z ∈ s, max z 0) - ∑ z ∈ s, z := by
    rw [two_mul, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ i
    · rw [abs_of_nonneg h,max_eq_left h]; ring
    · rw [abs_of_neg (by omega),max_eq_right (by omega)]; ring
  rw [sum_sub_distrib, mass, sum_const, nsmul_eq_mul, len]
  push_cast
  nlinarith
#print axioms tilted
end Mass
