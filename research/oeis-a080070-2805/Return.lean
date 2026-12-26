import Exclusion
namespace OMA.S_oeis_a080070
open BT

theorem read (a b : BT) (x y : List Bool) (e : a.word ++ x = b.word ++ y)
    (h : x.head? ≠ some true) (k : y.head? ≠ some true) :
    a = b ∧ x = y := by
  induction a generalizing b x y with
  | leaf =>
    cases b with
    | leaf => exact ⟨rfl,e⟩
    | node u v => exact (h (by change x = _ at e; rw [e]; rfl)).elim
  | node a c ia ic =>
    cases b with
    | leaf => exact (k (by change _ = y at e; rw [← e]; rfl)).elim
    | node b d =>
      simp only [word,List.cons_append,List.append_assoc,List.cons.injEq] at e
      obtain ⟨rfl,f⟩ := ia b _ _ e.2 (by simp) (by simp)
      obtain ⟨rfl,rfl⟩ := ic d _ _ (List.cons.inj f).2 h k
      exact ⟨rfl,rfl⟩

theorem flip (t : BT) : t.refl.word = (t.word.map not).reverse := by
  have cat (a b : BT) : (a.fappend b).word = a.word ++ b.word := by
    induction a <;> simp_all [word,fappend]
  induction t with
  | leaf => rfl
  | node a b ha hb => rw [BT.refl,cat]; simp [word,ha,hb]

def symm (n : Nat) := ((seqT n).word.map not).reverse = (seqT n).word

theorem criterion (n : Nat) : symm n ↔ gap n = n := by
  rw [symm,← flip, (sharp n).2]
  exact ⟨fun h => (read _ _ [] [] (by rw [W,h]) (by simp) (by simp)).1,congrArg word⟩

theorem earlier (n : Nat) (hn : 0 < n) :
    ¬ symm n ↔ ∃ j, n < j ∧ j + 2 ≤ n+n ∧ visit j := by
  rw [criterion]
  obtain ⟨v,w⟩ := first_visit n hn
  have b := (sharp n).1
  have c := excluded n
  have d : 0 < gap n := by
    have e : gap n ≠ 0 := by
      intro he
      have g := congrArg wt ((nz _).mp ((qz _).mp he))
      simp [W,wt] at g
      omega
    omega
  constructor
  · intro e
    exact ⟨n+gap n,by omega,by omega,v⟩
  · rintro ⟨j,hj,hk,ht⟩ he
    exact w (j-n) (by omega) (by omega) (by rwa [show n+(j-n)=j by omega])

def exceptions (n : Nat) := n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4

theorem reduction :
    (∀ n, symm n ↔ exceptions n) ↔
    ∀ n, 5 ≤ n → ∃ j, n < j ∧ j + 2 ≤ n+n ∧ visit j := by
  constructor
  · intro h n hn
    apply (earlier n (by omega)).mp
    rw [h,exceptions]
    omega
  · intro h n
    by_cases hn : 5 ≤ n
    · have e := (earlier n (by omega)).mpr (h n hn)
      unfold exceptions
      exact iff_of_false e (by omega)
    match n with
    | 0 => exact iff_of_true rfl (Or.inl rfl)
    | 1 => exact iff_of_true rfl (Or.inr (Or.inl rfl))
    | 2 => exact iff_of_true rfl (Or.inr (Or.inr (Or.inl rfl)))
    | 3 => exact iff_of_false (by unfold symm; decide) (by unfold exceptions; decide)
    | 4 => exact iff_of_true rfl (Or.inr (Or.inr (Or.inr rfl)))
    | _+5 => omega

#print axioms reduction
end OMA.S_oeis_a080070
