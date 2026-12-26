import Prefix
open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1 Finset
namespace Signed
variable (a d : ℤ)
theorem deadline (ha : 0 ≤ a) (v : ℤ) (hv : 0 < v) :
    (time a d v:ℤ) ≤ 16*v+17 := by
  let m := 2*v.toNat+2
  let s := range (8*m)
  let bad := s.filter (fun i => ¬ 0 < y a d (i+1+1))
  let small := s.filter fun i => x a d (i+1+1) ≤ v
  let p := Icc (1:ℤ) v
  let f := fun i : ℕ => x a d (i+1)
  have inj : Function.Injective f := fun _ _ e => Nat.succ.inj (x_injective a d e)
  have pc : p.card = v.toNat := by unfold p;rw [Int.card_Icc];omega
  have sc : small.card ≤ p.card := by
    have inj' : Function.Injective (fun i => f (i+1)) := fun _ _ e => Nat.succ.inj (inj e)
    rw [← card_image_of_injective small inj']
    apply card_le_card
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨x_succ_pos a d _,(mem_filter.mp hi).2⟩
  have bc : (rising a d m).card + bad.card = s.card := by
    unfold bad rising s
    rw [card_filter_add_card_filter_not]
  have rc := manyRises a d m (by unfold m;omega)
  by_contra! h
  have past : 8*m+1 < time a d v := by unfold m; omega
  let l := bad.image (fun j => v - y a d (j+1+1))
  have sub : s.image f ⊆ (p ∪ small.image f) ∪ insert (v - y a d 0) (insert (v - y a d 1) l) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    by_cases h1 : x a d (i+1) ≤ v
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨x_succ_pos a d _,h1⟩))
    by_cases h2 : x a d (i+1+1) ≤ v
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h2⟩,rfl⟩))
    have lt : i < 8*m := mem_range.mp hi
    have prev : ∃ j ≤ i+1, y a d j = v - x a d (i+1) := by
      by_contra! g
      apply h2
      apply greedy_le _ _ _ _ hv _ g
      intro k hk e
      have := x_injective a d (e.trans (at_time a d ha hv).symm)
      omega
    obtain ⟨j,hj,eq⟩ := prev
    apply mem_union_right
    change x a d (i+1) ∈ _
    cases j with
    | zero =>
      exact mem_insert.mpr (.inl (by omega))
    | succ j =>
      apply mem_insert_of_mem
      cases j with
      | zero => exact mem_insert.mpr (.inl (by change y a d 1 = _ at eq;omega))
      | succ j =>
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩ <;>
          change y a d (j+1+1) = v - x a d (i+1) at eq <;> omega
  have c := card_le_card sub
  rw [card_image_of_injective s inj] at c
  have := card_union_le (p ∪ small.image f) (insert (v-y a d 0) (insert (v-y a d 1) l))
  have := card_insert_le (v-y a d 0) (insert (v-y a d 1) l)
  have := card_union_le p (small.image f)
  have := card_insert_le (v-y a d 1) l
  have cl : l.card ≤ bad.card := card_image_le
  have cs : (small.image f).card ≤ small.card := card_image_le
  unfold m at *
  omega
#print axioms deadline
end Signed
