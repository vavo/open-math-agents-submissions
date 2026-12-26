import Bound
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Skyline
open Finset

def Block (x : ℕ → ℕ) (j g : ℕ) :=
  4*g ≤ x j ∧ ∃ p, p < j ∧ j-p ≤ g ∧ 4*g ≤ x p

def Edge (x : ℕ → ℕ) (g i j : ℕ) :=
  Block x j g ∧ g < j-i ∧ Sees x i j (2*g)

lemma outside {x : ℕ → ℕ} {i j g : ℕ} (e : Edge x g i j) : 4*g ≤ x i := by
  obtain ⟨⟨_,p,pj,d,big⟩,gap,v⟩ := e
  have ip : i < p := by omega
  have h := v.2 p ip pj
  by_contra! no
  have a := Nat.mul_lt_mul_of_pos_left no (show 0 < j-p by omega)
  have b := Nat.mul_le_mul_left (j-i) big
  have c := Nat.mul_le_mul_left (p-i) (show 2*g ≤ 4*g by omega)
  have eq := congrArg (· * (4*g)) (show j-i=j-p+(p-i) by omega)
  rw [Nat.add_mul] at eq
  omega

lemma cap (x : ℕ → ℕ) (i : ℕ) {g m : ℕ} (hg : 0 < g) (hm : g ≤ 2^m)
    (T : Finset ℕ) (ht : ∀ j ∈ T, Edge x g i j) :
    T.card*g ≤ (m+2)*x i := by
  let y := fun k => if k = i then x i else min (x k) (4*g)
  have yi : y i = x i := by simp [y]
  rw [← yi]
  apply downward y hg hm
  intro j hj
  have H := ht j hj
  have U := outside H
  obtain ⟨⟨high,p,pj,pd,ph⟩,gap,v⟩ := H
  have ip : i < p := by omega
  have yj : y j = 4*g := by simp [y,ne_of_gt v.1,min_eq_right high]
  have yp : y p = 4*g := by simp [y,ne_of_gt ip,min_eq_right ph]
  refine ⟨by omega,by omega,⟨v.1,?_⟩,Or.inr ⟨p,pj,pd,by omega⟩⟩
  intro k ik kj
  rw [yi,show y j-2*g = 2*g by omega]
  exact le_trans (Nat.mul_le_mul_left _ (show y k ≤ x k by
    simp [y, ne_of_gt ik])) (v.2 k ik kj)

open scoped Classical

def Trial (x : ℕ → ℕ) (N : ℕ) :=
  ∀ j < N, ∀ t < x j, t < ((range j).filter (fun i => Sees x i j t)).card

theorem crowded (x : ℕ → ℕ) {g m N : ℕ} (hg : 0 < g) (hm : g ≤ 2^m)
    (trial : Trial x N) (B : Finset ℕ) (hb : ∀ j ∈ B, j < N ∧ Block x j g) :
    B.card*g*g ≤ (m+2)*∑ i ∈ range N, x i := by
  classical
  have row : ∀ j ∈ B, g ≤ ∑ i ∈ range N, if Edge x g i j then 1 else 0 := by
    intro j hj
    obtain ⟨jn,H⟩ := hb _ hj
    have hi := H.1
    have cnt := trial j jn (2*g) (by omega)
    have cover : ((range j).filter (fun i => Sees x i j (2*g))) ⊆
        Ico (j-g) j ∪ ((range N).filter (fun i => Edge x g i j)) := by
      intro i h
      obtain ⟨_,v⟩ := mem_filter.mp h
      have ij := v.1
      by_cases small : j-i ≤ g
      · exact mem_union_left _ (mem_Ico.mpr ⟨by omega,ij⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),H,by omega,v⟩)
    have b := le_trans (card_le_card cover) (card_union_le _ _)
    rw [Nat.card_Ico] at b
    simp only [sum_boole, Nat.cast_id]
    omega
  have total := sum_le_sum row
  rw [sum_comm] at total
  simp only [sum_const] at total
  apply le_trans (Nat.mul_le_mul_right g total)
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [sum_boole, Nat.cast_id]
  exact cap x i hg hm _ fun j hj => (mem_filter.mp hj).2

#print axioms crowded
end Skyline
