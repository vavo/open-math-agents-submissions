import Orbit

namespace OMA.S_mo_214358

def upper (n a : ℕ) (op : ℕ → ℕ → ℕ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ n → op n j = j) ∧
  ∀ x, a ≤ x → x < n →
    op x 1 = x+1 ∧ (∀ j, 1 ≤ j → j ≤ n → x < op x j ∧ op x j ≤ n) ∧
    ∀ j, 1 ≤ j → j < n → op x (j+1) = op (op x j) (x+1)

theorem extend {op : ℕ → ℕ → ℕ} {n a : ℕ} (h : upper n (a+1) op)
    (an : a < n) : ∃ t, upper n a t := by
  let row := fun j : ℕ => (walk op a)^[j] n
  have first : row 1 = a+1 := h.1 _ (by omega) (by omega)
  have bounds : ∀ j, 1 ≤ j → j ≤ n → a < row j ∧ row j ≤ n := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj jn
      by_cases z : j = 0
      · subst j
        rw [first]
        omega
      obtain ⟨lo,hi⟩ := ih (by omega) (by omega)
      have e : row (j+1) = op (row j) (a+1) := Function.iterate_succ_apply' _ _ _
      rw [e]
      by_cases top : row j = n
      · rw [top,h.1 (a+1) (by omega) (by omega)]
        omega
      obtain ⟨l,u⟩ := (h.2 (row j) (by omega) (by omega)).2.1 (a+1) (by omega) (by omega)
      exact ⟨lt_trans lo l,u⟩
  let t := fun x => if x = a then row else op x
  have keep : ∀ x, a < x → t x = op x := fun x ax => if_neg (by omega)
  refine ⟨t, ?_, ?_⟩
  · intro j hj jn
    rw [keep n an,h.1 _ hj jn]
  intro x ax xn
  by_cases eq : x = a
  · subst x
    have new : t a = row := if_pos rfl
    rw [new]
    refine ⟨first,bounds,?_⟩
    intro j hj jn
    rw [keep (row j) (bounds j hj jn.le).1]
    exact Function.iterate_succ_apply' _ _ _
  obtain ⟨initial,range,step⟩ := h.2 x (by omega) xn
  rw [keep x (by omega)]
  refine ⟨initial,range,?_⟩
  intro j hj jn
  have gt := (range j hj jn.le).1
  rw [keep (op x j) (by omega),step j hj jn]

theorem build (n a : ℕ) (an : a ≤ n) : ∃ t, upper n a t := by
  by_cases eq : a = n
  · subst a
    exact ⟨fun _ j => j,fun _ _ _ => rfl,fun _ h l => (Nat.not_le_of_gt l h).elim⟩
  obtain ⟨op,h⟩ := build n (a+1) (by omega)
  exact extend h (by omega)
termination_by n-a
decreasing_by omega

theorem family : ∃ ops : ℕ → ℕ → ℕ → ℕ, ∀ n, 1 ≤ n → IsBadLaver n (ops n) := by
  have all : ∀ n, ∃ t, 1 ≤ n → IsBadLaver n t := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨t,h⟩ := build n 1 hn
      have succ : ∀ x ∈ Finset.Icc 1 n, t x 1 = x % n + 1 := by
        intro x hx
        obtain ⟨a,b⟩ := Finset.mem_Icc.mp hx
        by_cases e : x = n
        · rw [e,h.1 1 le_rfl hn,Nat.mod_self]
        rw [Nat.mod_eq_of_lt (by omega)]
        exact (h.2 x a (by omega)).1
      refine ⟨t,fun _ => ⟨?_,succ,?_⟩⟩
      · intro j hj
        exact h.1 _ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
      intro x hx j hj jn
      obtain ⟨l,u⟩ := Finset.mem_Icc.mp hx
      have jpos := (Finset.mem_Icc.mp hj).1
      by_cases e : x = n
      · rw [e,h.1 (j+1) (by omega) (by omega),h.1 j jpos jn.le,h.1 1 le_rfl hn,
          (h.2 j jpos jn).1]
      have row := h.2 x l (by omega)
      rw [row.1,row.2.2 j jpos jn]
    · exact ⟨fun _ _ => 0,fun h => (hn h).elim⟩
  exact Classical.axiomOfChoice all

#print axioms family
end OMA.S_mo_214358
