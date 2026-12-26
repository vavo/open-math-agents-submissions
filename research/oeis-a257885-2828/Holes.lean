import Surplus
open Finset OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1
namespace Signed

lemma holeSum (s : Finset ℤ) (N b : ℤ) 
    (bounds : ∀ i ∈ s, 0 < i ∧ i ≤ N+b)
    (skip : ∀ i ∈ s, i ≤ b ∨ N-b ≤ i) :
    ∃ k : ℤ, -(s.card:ℤ)*b ≤ (∑ i ∈ s, i) - k*N ∧ (∑ i ∈ s, i) - k*N ≤ s.card*b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,lo,up⟩ := ih (fun j hj => bounds j (mem_insert_of_mem hj))
      (fun j hj => skip j (mem_insert_of_mem hj))
    have v := bounds i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi,Nat.cast_succ,sum_insert hi]
    rcases skip i (mem_insert_self _ _) with h|h
    · exact ⟨k,by linarith,by linarith⟩
    · exact ⟨k+1,by linarith,by linarith⟩

lemma pin (N b z k : ℤ) (hn : 8*b^2 < N) (lo : 5*N ≤ 4*z) (hi : 4*z ≤ 7*N)
    (a : -2*b^2 ≤ z-k*N) (c : z-k*N ≤ 2*b^2) : False := by
  have pos : 0 ≤ N := by nlinarith
  by_cases h : k ≤ 1
  · nlinarith [mul_le_mul_of_nonneg_right h pos]
  · nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) pos]

lemma countPQ (a d : ℤ) (n : ℕ) :
    n ≤ (P a d n).card + (Q a d n).card := by
  have cnt : (plus a d n).card + (minus a d n).card = n+1 := by
    unfold plus minus
    rw [card_filter_add_card_filter_not,card_range]
  have inj : Function.Injective (fun i => -y a d i) :=
    fun _ _ e => y_injective a d (neg_injective e)
  have neg : ((minus a d n).image fun i => -y a d i).card - ({0} : Finset ℤ).card ≤
      (Q a d n).card := le_card_sdiff _ _
  rw [card_image_of_injective _ inj,card_singleton] at neg
  unfold P
  rw [card_image_of_injective _ (y_injective a d)]
  omega

lemma holes (s : Finset ℤ) (N b : ℤ) (hn : 0 ≤ N) (hb : 0 ≤ b)
    (sub : s ⊆ Icc 1 (N+b)) (full : ∀ i : ℤ, b < i → i < N-b → i ∈ s) :
    ∃ k : ℤ, -((N+b-s.card)*b) ≤ (∑ i ∈ Icc 1 (N+b), i) - (∑ i ∈ s, i) - k*N ∧
      (∑ i ∈ Icc 1 (N+b), i) - (∑ i ∈ s, i) - k*N ≤ (N+b-s.card)*b := by
  have cnt := card_le_card sub
  rw [Int.card_Icc] at cnt
  let u := Icc 1 (N+b) \ s
  have c : (u.card:ℤ) = N+b-s.card := by
    unfold u
    rw [card_sdiff_of_subset sub,Int.card_Icc];omega
  have h := holeSum u N b (by
    intro i hi;exact mem_Icc.mp (mem_sdiff.mp hi).1) (by
    intro i hi
    by_contra! miss
    exact (mem_sdiff.mp hi).2 (full i miss.1 miss.2))
  rw [c,neg_mul] at h
  unfold u at h
  rw [← eq_sub_of_add_eq (sum_sdiff sub (f := fun i => i))]
  exact h
#print axioms holes
end Signed
