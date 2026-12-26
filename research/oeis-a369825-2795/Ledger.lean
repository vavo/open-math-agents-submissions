import LeanBase

namespace Ledger
open OMA.S_oeis_a369825 OMA.PrimeEntrance UniqueFactorizationMonoid

theorem step (i : ℕ) (hi : 3 ≤ i) :
    ∃ w m : ℕ, 0 < w ∧ 0 < m ∧ a i = w*m ∧
    radical (history (i-1)).prod = w * radical (a (i-2)) ∧
    ∀ j, 0 < j → j < m → w*j ∈ history (i-1) := by
  let l := history (i-1)
  have len : l.length = i-1 := history_length _
  have prod : l.prod ≠ 0 := (history_regular _).1
  have pos := (quotient_properties l (by omega) prod).1
  have eq : a i = nextTerm l := by
    change a i = nextTerm (history (i-1))
    conv_lhs => rw [← show i-1+1 = i by omega]
    simp [a,history_next _ (show 2 ≤ i-1 by omega)]
  obtain ⟨⟨hp,⟨m,hm⟩,_⟩,hmin⟩ := next_spec l pos
  refine ⟨quotient l,m,pos,Nat.pos_of_ne_zero (fun hz => ?_),eq.trans hm,?_,?_⟩
  · simp [hm,hz] at hp
  · have e := lookup_entry (i-1) (i-1-2) (by omega)
    rw [show i-1-2+1=i-2 by omega] at e
    have hdiv := radical_dvd_radical (member_dvd_product
      (entry_mem (n:=i-1) (j:=i-2) (by omega) (by omega))) prod
    change radical l.prod = (radical l.prod / radical l[l.length-2]!) * _
    rw [len,show l[i-1-2]! = a (i-2) from e,Nat.div_mul_cancel hdiv]
  · intro j hj hjm
    by_contra h
    have hh := hmin ⟨Nat.mul_pos pos hj,dvd_mul_right _ _,h⟩
    rw [hm] at hh
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hjm pos)) hh

theorem injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : a i = a j) : i = j := by
  have aux (r s : ℕ) (hr : 1 ≤ r) (hlt : r < s) (h : a r = a s) : False := by
    have hd := (history_regular (s-1+1)).2
    rw [history_snoc,show s-1+1=s by omega] at hd
    have hmem := entry_mem (n:=s-1) hr (by omega)
    rw [h] at hmem
    simp [List.nodup_append] at hd
    exact hd.2 _ hmem rfl
  exact le_antisymm (le_of_not_gt fun h => aux _ _ hj h he.symm)
    (le_of_not_gt fun h => aux _ _ hi h he)

theorem small (j q : ℕ) (hj : 1 ≤ j) (hq : 2 ≤ q)
    (fresh : ¬ q ∣ (history j).prod) :
    a j ≤ radical (a j) * q := by
  by_cases h : 3 ≤ j
  · obtain ⟨w,m,hw,hm,he,hr,hb⟩ := step j h
    have hmq : m ≤ q := by
      by_contra! hh
      apply fresh
      conv_rhs => rw [← show j-1+1=j by omega,history_snoc,List.prod_append]
      exact ((dvd_mul_left q w).trans (member_dvd_product (hb q (by omega) hh))).trans
        (dvd_mul_right _ _)
    have hsf : Squarefree w := (squarefree_radical (a:=(history (j-1)).prod)).squarefree_of_dvd
      (Dvd.intro _ hr.symm)
    have hw' : w ∣ radical (a j) :=
      (dvd_radical_iff hsf.isRadical (by rw [he]; exact (Nat.mul_pos hw hm).ne')).mpr
        (Dvd.intro m he.symm)
    exact he.le.trans (Nat.mul_le_mul (Nat.le_of_dvd (Nat.radical_pos _) hw') hmq)
  · have hj' : a j ≤ 2 := by interval_cases j <;> decide
    exact hj'.trans (hq.trans (Nat.le_mul_of_pos_left _ (Nat.radical_pos _)))

#print axioms step
#print axioms small
end Ledger
