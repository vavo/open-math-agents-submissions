import Coverage
open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1 Finset
namespace Signed
variable (a d : ℤ)
theorem capVertex (n : ℕ) : x a d (n+1) ≤ 2*(n:ℤ)+3 := by
  let s := range (n+1)
  let r := (s.image (x a d)) ∪ (s.image fun i => x a d n + y a d i)
  have cr : r.card ≤ 2*n+2 := by
    have e := card_union_le (s.image (x a d)) (s.image fun i => x a d n + y a d i)
    have b : (s.image (x a d)).card ≤ s.card := card_image_le
    have c : (s.image fun i => x a d n + y a d i).card ≤ s.card := card_image_le
    have cs : s.card = n+1 := card_range _
    unfold r;omega
  by_contra! h
  have sub : Icc (1:ℤ) (2*n+3) ⊆ r := by
    intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    by_contra bad
    apply (lt_of_le_of_lt hi h).not_ge
    apply greedy_le a d n m lo
    · intro i li e
      exact bad (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩))
    · intro i li e
      exact bad (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),by omega⟩))
  have := card_le_card sub
  rw [Int.card_Icc] at this
  omega

noncomputable def rising (m : ℕ) := (range (8*m)).filter (fun i => 0 < y a d (i+1+1))

theorem manyRises (m : ℕ) (hm : 0 < m) : m < (rising a d m).card := by
  let r := rising a d m
  let s := (range (8*m)).filter (fun i => ¬ 0 < y a d (i+1+1))
  have cnt : r.card + s.card = 8*m :=
    by unfold r rising s;rw [card_filter_add_card_filter_not,card_range]
  let neg := fun i : ℕ => -y a d (i+1+1)
  have inj : Set.InjOn neg ↑s := by
    intro i hi j hj h
    exact Nat.succ.inj (Nat.succ.inj (y_injective a d (neg_injective h)))
  have low := triangle (s.image neg) (by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    unfold neg
    have := (mem_filter.mp hi).2
    have := y_succ_ne a d (i+1)
    omega)
  rw [card_image_of_injOn inj,sum_image inj] at low
  unfold neg at low
  rw [sum_neg_distrib] at low
  have up : ∑ i ∈ r, y a d (i+1+1) ≤ r.card * (16*(m:ℤ)+3) := by
    calc
      _ ≤ ∑ _i ∈ r, (16*(m:ℤ)+3) := by
        apply sum_le_sum
        intro i hi
        have lt := mem_range.mp (mem_filter.mp hi).1
        have := capVertex a d (i+1)
        have := x_succ_pos a d i
        rw [difference_eq]
        omega
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have tot : (∑ i ∈ r, y a d (i+1+1)) + (∑ i ∈ s, y a d (i+1+1)) =
      x a d (8*m+1) - x a d 1 := by
    unfold r rising s
    rw [sum_filter_add_sum_filter_not]
    simp only [difference_eq]
    exact sum_range_sub (fun i => x a d (i+1)) (8*m)
  change m < r.card
  by_contra! bad
  have rr : (r.card:ℤ) ≤ m := by omega
  have ss : 7*(m:ℤ) ≤ s.card := by omega
  have mm : 1 ≤ (m:ℤ) := by omega
  have start : x a d 1 ≤ 3 := by simpa using capVertex a d 0
  have last := x_succ_pos a d (8*m)
  nlinarith [mul_le_mul_of_nonneg_right rr (show 0 ≤ 16*(m:ℤ)+3 by omega),
    mul_le_mul_of_nonneg_right ss (show 0 ≤ (s.card:ℤ)+1 by omega),
    mul_le_mul_of_nonneg_left ss (show 0 ≤ 7*(m:ℤ) by omega)]
#print axioms manyRises
end Signed
