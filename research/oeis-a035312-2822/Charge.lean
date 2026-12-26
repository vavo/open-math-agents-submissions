import Window
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ} (h : IsZorach T)
def score (T : ℕ → ℕ → ℕ) (i : ℕ) := 2*T i 0 + T (i-1) 0

include h
lemma oldOne {i j : ℕ} (j1 : 1 ≤ j) (ji : j ≤ i) :
    T i 0 + T (i-1) 0 ≤ T i j := by
  have e : T i 1 = T i 0 + T (i-1) 0 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact pascal h (Nat.zero_le r)
  rw [← e]
  rcases Nat.eq_or_lt_of_le j1 with eq|lt
  · rw [eq]
  · exact (rowIncreasing h i 1 j lt ji).le

lemma oldTwo {i j : ℕ} (j2 : 2 ≤ j) (ji : j ≤ i) :
    T i 0 + 2*T (i-1) 0 + T (i-2) 0 ≤ T i j := by
  have e : T i 2 = T i 0 + 2*T (i-1) 0 + T (i-2) 0 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [show 2+r=r+1+1 by omega, pascal h (show 1 ≤ r+1 by omega),
      pascal h (Nat.zero_le (r+1)), pascal h (Nat.zero_le r),
      show r+1+1-1=r+1 by omega, show r+1+1-2=r by omega]
    omega
  rw [← e]
  rcases Nat.eq_or_lt_of_le j2 with eq|lt
  · rw [eq]
  · exact (rowIncreasing h i 2 j lt ji).le

theorem payOne {v i j m : ℕ} (j1 : 1 ≤ j) (ji : j ≤ i)
    (hit : rowFrom T (v+1) m 1 = T i j) :
    score T i + T (i-1) 0 + T (v-1) 0 ≤ score T v + 2*m := by
  simp only [rowFrom,Nat.add_sub_cancel] at hit
  have := oldOne h j1 ji
  unfold score
  omega

theorem payTwo {v i j m : ℕ} (j2 : 2 ≤ j) (ji : j ≤ i) (v1 : 1 ≤ v)
    (hit : rowFrom T (v+1) m 2 = T i j) :
    2 * score T i + 3 * score T (i-1) + T (i-2) 0 ≤ 4 * (score T v + m) := by
  have := oldTwo h j2 ji
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  simp only [rowFrom,Nat.add_sub_cancel] at hit
  rw [pascal h (Nat.zero_le r)] at hit
  unfold score
  rw [show i-1-1=i-2 by omega, Nat.succ_sub_one]
  rw [Nat.succ_eq_add_one] at hit ⊢
  omega

#print axioms payOne
#print axioms payTwo
end OMA.S_oeis_a035312
