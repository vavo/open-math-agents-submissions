import Inversion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace OMA.GreedyQueens
open OMA.S_oeis_a286297 Finset

private theorem unionCost (A B : Finset ℤ) (w : ℤ → ℤ) (pos : ∀ x, 0 ≤ w x) :
    ∑ x ∈ A ∪ B, w x ≤ (∑ x ∈ A, w x) + ∑ x ∈ B, w x := by
  rw [← sum_union_inter]
  have h' : 0 ≤ ∑ x ∈ A ∩ B, w x := sum_nonneg fun i _ => pos i
  omega

/-- The total duration of all completed overtakes at d is paid for
by lower colors and two possible future blocking times per overtake. -/
theorem duration {k : ℕ} {z d : ℤ} (hd : 0 < d) (n : leftAt k z d)
    (S : Finset ℤ) (j : ℤ → ℤ)
    (enum : ∀ x l, x < z → d < l → leftAt k x l → x ∈ S ∧ j x = l)
    (valid : ∀ x ∈ S, x < z ∧ d < j x ∧ leftAt k x (j x)) :
    (∑ x ∈ S, max (z-x) 0) ≤
    (∑ x ∈ S.filter (fun x => a (idx (x+d) (-d)) < k), max (z-x) 0) +
    ((∑ x ∈ S, max (z-(x+(j x-d))) 0) + ∑ x ∈ S, max (z-(x+2*(j x-d))) 0) := by
  let A := S.filter (fun x => a (idx (x+d) (-d)) < k)
  let f := fun x => x+(j x-d)
  let g := fun x => x+2*(j x-d)
  let w := fun x => max (z-x) 0
  have pos : ∀ x, 0 ≤ w x := fun _ => le_max_right _ _
  have sub : S ⊆ A ∪ (S.image f ∪ S.image g) := by
    intro x hx
    obtain ⟨h,b,m⟩ := valid x hx
    rcases parent hd b h m n with small | ⟨y,l,t,r,s,e⟩
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,small⟩))
    obtain ⟨hy,rfl⟩ := enum y l (by omega) r t
    apply mem_union.mpr
    right
    rcases e with e|e
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨y,hy,e.symm⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨y,hy,e.symm⟩))
  have first : ∑ x ∈ S, w x ≤ ∑ x ∈ A ∪ (S.image f ∪ S.image g), w x :=
    sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x)
  refine first.trans ((unionCost _ _ w pos).trans (add_le_add le_rfl ?_))
  refine (unionCost _ _ w pos).trans (add_le_add ?_ ?_)
  · exact sum_image_le_of_nonneg (g := f) (f := w) (fun x _ => pos x)
  · exact sum_image_le_of_nonneg (g := g) (f := w) (fun x _ => pos x)

#print axioms duration
end OMA.GreedyQueens
