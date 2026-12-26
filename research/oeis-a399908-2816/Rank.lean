import Banded
open Finset
namespace OMA.S_oeis_a399908
variable {a : ℕ → ℕ → ℕ}
def free (a : ℕ → ℕ → ℕ) (r x : ℕ) :=
  ∀ i < r, ∀ j : ℕ, 0 < j → partialSum a i j ≠ x

open scoped Classical
noncomputable def slots (a : ℕ → ℕ → ℕ) (r X : ℕ) :=
  (Icc 1 X).filter (free a r)

lemma add (a : ℕ → ℕ → ℕ) (r k : ℕ) :
    partialSum a r (k+1) = partialSum a r k + a r k := sum_range_succ _ _

lemma inc (g : greedy a) (r : ℕ) : StrictMono (partialSum a r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [add]
  exact Nat.lt_add_of_pos_right (g r k).1.1

lemma cost (g : greedy a) (r k : ℕ) :
    (slots a r (partialSum a r k)).card ≤ T k := by
  induction k with
  | zero => simp [slots,partialSum,T]
  | succ k ih =>
    let S := partialSum a r k
    let U := (range (k+1)).image (fun j => S+a r j)
    have sub : slots a r (partialSum a r (k+1)) ⊆ slots a r S ∪ U := by
      intro z hz
      obtain ⟨q,f⟩ := mem_filter.mp hz
      obtain ⟨zp,b⟩ := mem_Icc.mp q
      rw [add] at b
      change z ≤ S+a r k at b
      rcases le_or_gt z S with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨zp,h⟩,f⟩)
      apply mem_union_right
      by_contra e
      have ok : allowed a r k (z-S) := by
        refine ⟨by omega,?_,?_⟩
        · exact fun j hj eq => e (mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩)
        · intro i hi j hj en
          apply f i hi j hj
          change S+(z-S) = _ at en
          omega
      have := (g r k).2 ok
      exact e (mem_image.mpr ⟨k,mem_range.mpr (by omega),by omega⟩)
    have l : U.card ≤ k+1 := card_image_le.trans (card_range _).le
    rw [Tstep]
    exact le_trans (card_le_card sub)
      ((card_union_le ..).trans (Nat.add_le_add ih l))

lemma gap (g : greedy a) {r k X : ℕ} (m : (slots a r X).card ≤ T (k+1)) :
    
    (slots a (r+1) X).card ≤ T k := by
  let Y := max X (partialSum a r (k+1))
  have sm : X ≤ Y := le_max_left ..
  have bg : partialSum a r (k+1) ≤ Y := le_max_right ..
  let F := slots a (r+1) X
  let P := (Icc 1 (k+1)).image (partialSum a r)
  have size : P.card = k+1 := by
    rw [card_image_of_injective _ (inc g r).injective,Nat.card_Icc];omega
  have sub : F ∪ P ⊆ slots a r Y := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨q,f⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Icc_subset_Icc_right sm q,fun i hi => f i (by omega)⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨p,u⟩ := mem_Icc.mp ht
      have v := inc g r (show 0 < t from p)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by simpa [partialSum,Nat.one_le_iff_ne_zero] using v.ne',((inc g r).monotone u).trans bg⟩,?_⟩
      cases t with
      | zero => omega
      | succ j =>
        rw [add]
        exact fun i hi t ht eq => (g r j).1.2.2 i hi t ht eq.symm
  have dis : Disjoint F P := by
    apply disjoint_left.mpr
    intro z hz hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hz).2 r (by omega) j (mem_Icc.mp hj).1 rfl
  have ub : (slots a r Y).card ≤ T (k+1) := by
    rcases le_total X (partialSum a r (k+1)) with hh|hh
    · unfold Y; rw [max_eq_right hh]; exact cost g r (k+1)
    · unfold Y; rw [max_eq_left hh]; exact m
  have h := (card_le_card sub).trans ub
  rw [card_union_of_disjoint dis,size,Tstep] at h
  exact Nat.le_of_add_le_add_right h

end OMA.S_oeis_a399908
