import Departure
open OMA.S_oeis_a394514 A394514F
namespace Departure

noncomputable def term (n : ℕ) := (terms n).getD 0 0

theorem tripleAt (k : ℕ) :
    triple (terms (k+1)) (term k) (term (k+1)) (term (k+2)) := by
  exact ⟨rfl,rfl,rfl⟩

theorem present (k : ℕ) : term k ∈ terms (k+1) := by
  cases k with
  | zero => exact List.mem_cons_of_mem _ List.mem_cons_self
  | succ k =>
    show _ ∈ _ :: _
    exact List.mem_cons_of_mem _ (List.mem_cons_self)

theorem included {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ e => e
  | succ j _ ih => exact fun _ e => List.mem_cons_of_mem _ (ih e)

theorem distinct : Function.Injective term := by
  have aux (i j : ℕ) (h : i < j) : term i ≠ term j := by
    cases j with
    | zero => omega
    | succ j =>
      have m : term i ∈ terms j := by
        by_cases hi : i=j
        · subst i; cases j with
          | zero => decide
          | succ => exact List.mem_cons_self
        exact included (by omega : i+1 ≤ j) (present i)
      intro e
      exact (next_spec (terms j) (inv j).2.2.1).1 (e ▸ m : term (j+1) ∈ terms j)
  intro i j e
  rcases lt_trichotomy i j with b|b|b
  · exact (aux i j b e).elim
  · exact b
  · exact (aux j i b e.symm).elim

def last (b k : ℕ) := term k ≤ b ∧ ∀ j > k, b < term j

theorem departure (b : ℕ) (hb : 2 ≤ b) : ∃ k, last b k := by
  let S := {n | term n ≤ b}
  have f : S.Finite := (Set.finite_Iic b).preimage distinct.injOn
  have hn : S.Nonempty := ⟨0,hb⟩
  refine ⟨sSup S,Nat.sSup_mem hn f.bddAbove,?_⟩
  intro j hj
  by_contra! he
  exact (not_le.mpr hj) (le_csSup f.bddAbove (show j ∈ S from he))

theorem through {b k d m : ℕ} (h : last b k) (hd : 1 < d)
    (hy : d ∣ term (k+1)) (hm : 0 < m) (hle : m ≤ b) (hm' : d ∣ m) :
    m ∈ terms k := by
  have h1 := h.2 (k+1) (by omega)
  have h2 := h.2 (k+2) (by omega)
  have ht := h.1
  have hc := clear (tripleAt k) (by omega) hm (by omega)
    (lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hm' hy))) (present k)
  change m ∈ term (k+1) :: terms k at hc
  exact (List.mem_cons.mp hc).resolve_left (by omega)
end Departure
#print axioms Departure.through
