import Sums
open Finset
namespace Signed

lemma rise_bound (s : Finset ℤ) (t : ℤ) (ht : 0 < t) (pos : ∀ x ∈ s, 0 < x)
    (gap : ∀ x ∈ s, x + t ∉ s) :
    2 * (s.card : ℤ)^2 - t * s.card ≤ 2 * ∑ x ∈ s, x := by
  let r := s.image (fun i => i+t)
  have inj : Set.InjOn (fun i => i+t) ↑s := fun _ _ _ _ h => add_right_cancel h
  have dis : Disjoint s r := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact gap j hj hi
  have b := triangle (s ∪ r) (by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact pos x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact add_pos (pos i hi) ht)
  rw [sum_union dis,card_union_of_disjoint dis] at b
  unfold r at b
  rw [sum_image inj,card_image_of_injOn inj,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_add] at b
  nlinarith [Int.natCast_nonneg s.card]

lemma fall_bound (s w : Finset ℤ) (f : ℤ → ℤ)
    (pos : ∀ x ∈ s, 0 < f x)
    (decr : ∀ x ∈ s, f x < x)
    (inj : Set.InjOn f ↑s)
    (diff : Set.InjOn (fun i => i - f i) ↑s)
    (wp : ∀ x ∈ w, 0 < x)
    (dis : Disjoint (s.image f) w) :
    2 * (s.card : ℤ)^2 + 2 * w.card * (s.card:ℤ) - 2 * ∑ x ∈ w, x ≤
      2 * ∑ x ∈ s, x := by
  have b := triangle (s.image f ∪ w) (by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact pos i hi
    exact wp x h)
  rw [sum_union dis,card_union_of_disjoint dis,sum_image inj,card_image_of_injOn inj,
      Nat.cast_add] at b
  have c := image_bound _ _ diff (fun i hi => sub_pos.mpr (decr i hi))
  rw [sum_sub_distrib] at c
  nlinarith [Int.natCast_nonneg s.card,Int.natCast_nonneg w.card]

#print axioms fall_bound
end Signed
