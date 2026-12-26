import Bound
open Finset OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1
namespace Signed
def excess (s : Finset ℤ) : ℤ := 2*(∑ z ∈ s, z) - s.card * (s.card+1:ℤ)

theorem covers (s : Finset ℤ) (pos : ∀ i ∈ s, 0 < i)
    (t : ℤ) (ht : 0 < t) (h : excess s ≤ 2*((s.card:ℤ)-t)) : t ∈ s := by
  by_contra miss
  have b := triangle (insert t s) (by
    intro i hi
    rcases mem_insert.mp hi with rfl|h'
    · exact ht
    exact pos i h')
  rw [card_insert_of_notMem miss,sum_insert miss,Nat.cast_succ] at b
  unfold excess at h
  linarith

variable (a d : ℤ) (n : ℕ)
noncomputable def plus := (range (n+1)).filter fun i => 0 < y a d i
noncomputable def minus := (range (n+1)).filter fun i => ¬ 0 < y a d i
noncomputable def P := (plus a d n).image (y a d)
noncomputable def Q := (minus a d n).image (fun i => -y a d i) \ {0}

lemma balance :
    (∑ z ∈ P a d n, z) - (∑ z ∈ Q a d n, z) = d+x a d n-a := by
  have inj : Function.Injective (fun i => -y a d i) :=
    fun _ _ e => y_injective a d (neg_injective e)
  have total : ∑ i ∈ range (n+1), y a d i = d + x a d n - a := by
    induction n with
    | zero => simp only [sum_range_succ,sum_range_zero,zero_add];change d = d+a-a;omega
    | succ k ih => rw [sum_range_succ,ih,difference_eq];omega
  have zero (s : Finset ℤ) : (∑ z ∈ s.erase 0, z) = ∑ z ∈ s, z := by
    by_cases h : (0:ℤ) ∈ s
    · simpa using sum_erase_add _ id h
    rw [erase_eq_of_notMem h]
  unfold P Q plus minus
  rw [sdiff_singleton_eq_erase,zero,
      sum_image (y_injective a d).injOn,sum_image inj.injOn,sum_neg_distrib,sub_neg_eq_add]
  rw [← total]
  exact sum_filter_add_sum_filter_not _ _ _

theorem both (t : ℤ) (ht : 0 < t)
    (h : (P a d n).card = (Q a d n).card + 2)
    (small : excess (P a d n) ≤ 2*((P a d n).card-t))
    (high : excess (P a d n) ≤ 2*(d+x a d n-a-(Q a d n).card-3-t)) :
    (∃ j ≤ n, y a d j = t) ∧ (∃ j ≤ n, y a d j = -t) := by
  have bal := balance a d n
  have q : excess (Q a d n) ≤ 2*((Q a d n).card-t) := by
    unfold excess at high ⊢
    rw [h,Nat.cast_add,Nat.cast_ofNat] at high
    linarith
  have pos : ∀ i ∈ P a d n, 0 < i := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hk).2
  have neg : ∀ i ∈ Q a d n, 0 < i := by
    intro i hi
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp mem
    have := (mem_filter.mp hk).2
    rw [mem_singleton] at ne
    omega
  obtain ⟨j,hj,eq⟩ := mem_image.mp (covers _ pos t ht small)
  obtain ⟨k,hk,eq'⟩ := mem_image.mp (mem_sdiff.mp (covers _ neg t ht q)).1
  have := mem_range.mp (mem_filter.mp hj).1
  have := mem_range.mp (mem_filter.mp hk).1
  exact ⟨⟨j,by omega,eq⟩,⟨k,by omega,by omega⟩⟩
#print axioms both
end Signed
