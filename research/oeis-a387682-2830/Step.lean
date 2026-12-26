import Debut
open OMA.S_oeis_a387682 OMA.P_oeis_a387682_R1_H2
namespace Debut
variable {p q k : ℕ} {s : List ℕ}

lemma small (hp : p.Prime) (hq : q.Prime) (h : p ≤ q) (fresh : New p (terms k)) :
    New q (terms k) := by
  rcases h.eq_or_lt with he|lt
  · subst q;exact fresh
  induction k with
  | zero =>
    have p2 : p ≠ 2 := by
      intro eq
      exact fresh 2 (by simp [terms]) (by rw [eq])
    have q2 : 2 < q := by have := hp.one_lt;omega
    have ne2 : ¬q ∣ 2 := fun dv => q2.not_ge (Nat.le_of_dvd (by decide) dv)
    have ne4 : ¬q ∣ 4 := by
      intro dv
      exact ((hq.dvd_mul.mp (show q ∣ 2*2 from dv)).elim ne2 ne2)
    intro i hi
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact ne4
    · exact ne2
    · exact hq.not_dvd_one
  | succ n ih =>
    rw [terms] at fresh ⊢
    have f : New p (terms n) := fun i hi => fresh i (List.mem_cons_of_mem _ hi)
    specialize ih f
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact order (inv_terms n).1 hp hq lt f ih
    exact ih _ mem

lemma riseShare (hs : Inv s) (h : s.getD 1 0 < s.getD 0 0) :
    1 < Nat.gcd (next s) (s.getD 0 0) ∧ 1 < Nat.gcd (next s) (s.getD 1 0) := by
  let U := {m : ℕ | 0 < m ∧ m ∉ s ∧ 1 < Nat.gcd m (s.getD 0 0) ∧ 1 < Nat.gcd m (s.getD 1 0)}
  have e : next s = sInf U := by unfold OMA.S_oeis_a387682.next;rw [if_pos h]
  have ne : U.Nonempty := by
    by_contra b
    have pos := (next_spec _ hs).1
    rw [e,Set.not_nonempty_iff_eq_empty.mp b] at pos
    simp at pos
  rw [e]
  exact (Nat.sInf_mem ne).2.2

lemma upBound (hp : p.Prime) (f : New p s) (h : s.getD 1 0 < s.getD 0 0)
    (hq : q.Prime) (d : q ∣ s.getD 0 0) (e : q ∣ s.getD 1 0) :
    next s ≤ p*q := by
  unfold OMA.S_oeis_a387682.next
  rw [if_pos h]
  apply Nat.sInf_le
  refine ⟨Nat.mul_pos hp.pos hq.pos,fun m => f _ m (dvd_mul_right _ _),?_,?_⟩
  · exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))
      (Nat.dvd_gcd (dvd_mul_left q p) d))
  · exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))
      (Nat.dvd_gcd (dvd_mul_left q p) e))

theorem exceptional (hp : p.Prime) (f : New p (terms k))
    (big : p*p ≤ next (terms k)) : (terms k).getD 0 0 ≤ p := by
  have h : (terms k).getD 1 0 < (terms k).getD 0 0 := by
    by_contra bad
    have := down (inv_terms k).1 bad hp f
    have := hp.one_lt
    nlinarith
  have na : ¬ 1 < Nat.gcd ((terms k).getD 0 0) ((terms k).getD 1 0) := by
    intro g
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd g.ne'
    have u := dvd_trans d (Nat.gcd_dvd_left _ _)
    have v := dvd_trans d (Nat.gcd_dvd_right _ _)
    have lt : q < p := by
      by_contra! bad
      exact small hp hq bad f _ (old 0 (by have := (inv_terms k).1.2.2.2.1;omega)) u
    exact (Nat.mul_lt_mul_of_pos_left lt hp.pos).not_ge (big.trans (upBound hp f h hq u v))
  cases k with
  | zero => exact False.elim (na (by decide))
  | succ k =>
    have oldf : New p (terms k) := fun i hi => f i (List.mem_cons_of_mem _ hi)
    exact down (inv_terms k).1 (fun u => na (riseShare (inv_terms k).1 u).1) hp oldf
#print axioms exceptional
end Debut
