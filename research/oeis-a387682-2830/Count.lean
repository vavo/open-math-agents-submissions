import Step
import Mathlib.Data.Finset.Card
open OMA.S_oeis_a387682 OMA.P_oeis_a387682_R1_H2
namespace Debut
variable {p k : ℕ}

lemma charge (hp : p.Prime) (f : New p (terms k)) :
    (terms k).length + (if (terms k).getD 0 0 ≤ p then 1 else 0) ≤
      ((terms k).filter fun v => decide (v < p*p)).length +
      ((terms k).filter fun v => decide (v ≤ p)).length := by
  have p2 : p ≠ 2 := by
    intro e
    have two : ∀ n : ℕ, 2 ∈ terms n := by
      intro n
      induction n with
      | zero => simp [terms]
      | succ n ih => exact List.mem_cons_of_mem _ ih
    exact f 2 (two k) (by rw [e])
  have p3 : 3 ≤ p := by have := hp.one_lt;omega
  have big : 4 < p*p := by nlinarith
  induction k with
  | zero =>
    have h : 2 < p*p := by omega
    have p1 : 1 ≤ p := by omega
    have pp : 2 ≤ p := by omega
    have j : 1 < p*p := by omega
    simp only [terms,List.filter_cons,List.getD,List.getElem?_cons_zero,Option.getD_some,
      decide_eq_true_eq, big,h,j,p1,pp,List.filter_nil,List.length_cons,List.length_nil]
    by_cases u : 4 ≤ p <;> simp [u]
  | succ n ih =>
    have oldf : New p (terms n) := fun i hi => f i (List.mem_cons_of_mem _ hi)
    have g := exceptional hp oldf
    specialize ih oldf
    rw [terms,List.length_cons,List.filter_cons,List.filter_cons]
    change (terms n).length + 1 + (if next (terms n) ≤ p then 1 else 0) ≤ _
    simp only [decide_eq_true_eq]
    by_cases u : next (terms n) < p*p <;>
      by_cases v : next (terms n) ≤ p <;>
      by_cases w : (terms n).getD 0 0 ≤ p <;>
      simp only [u,v,w,if_false,if_true,List.length_cons] at ih ⊢ <;> omega

lemma few (s : List ℕ) (nd : s.Nodup) (k : ℕ) :
    (s.filter fun v => decide (v < k)).length ≤ k := by
  let t := s.filter fun v => decide (v < k)
  have sub : t.toFinset ⊆ Finset.range k := by
    intro i hi
    exact Finset.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (nd.filter _),Finset.card_range] at c
  exact c

theorem deadline (hp : p.Prime) : ∃ x ∈ terms (p*p+p), p ∣ x := by
  by_contra! miss
  have a := charge hp miss
  obtain ⟨h,b⟩ := inv_terms (p*p+p)
  have r := few _ h.1 (p*p)
  have s := few _ h.1 (p+1)
  simp only [Nat.lt_succ_iff] at s
  omega
#print axioms deadline
end Debut
