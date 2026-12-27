import Separate

namespace OMA.S_mo_214358

variable {n : ℕ} {op : ℕ → ℕ → ℕ} (h : IsBadLaver n op)
include h

theorem dip {u a : ℕ} (hu : 1 ≤ u) (un : u < n) (ha : 1 ≤ a)
    (b : ℕ) (ab : a < b) (bn : b ≤ n) (le : op u b ≤ op u a) :
    ∃ t, a ≤ t ∧ t < b ∧ op u t = n := by
  induction b with
  | zero => omega
  | succ b ih =>
    have pos : 1 ≤ b := by omega
    obtain ⟨lo,hi⟩ := above h u hu un b pos (by omega)
    by_cases top : op u b = n
    · exact ⟨b,by omega,by omega,top⟩
    rw [next h hu un pos (by omega)] at le
    have rise := (above h _ (by omega) (lt_of_le_of_ne hi top) (u+1) (by omega) (by omega)).1
    have strict := lt_of_lt_of_le rise le
    have diff : a ≠ b := by intro e; subst b; omega
    obtain ⟨t,l,r,e⟩ := ih (by omega) (by omega) strict.le
    exact ⟨t,l,by omega,e⟩

omit h in
def overlap (op : ℕ → ℕ → ℕ) (n u x y : ℕ) : Prop :=
  x < y ∧ y < n ∧ u < op u (x+1) ∧ op u (x+1) < n ∧
    visits op n y u ∧ visits op n y (op u (x+1))

theorem reset {x y u : ℕ} (hu : 1 ≤ u) (o : overlap op n u x y) :
    ∃ t, x+1 < t ∧ t ≤ y ∧ op u t = n := by
  obtain ⟨xy,yn,lo,hi,a,b⟩ := o
  have le := no_skip h (by omega) yn lo a b
  obtain ⟨t,l,r,e⟩ := dip h hu (by omega) (by omega) (y+1) (by omega) (by omega) le
  have ne : t ≠ x+1 := by intro eq; subst t; omega
  exact ⟨t,by omega,by omega,e⟩

theorem double_reset {x y z w u : ℕ} (hu : 1 ≤ u)
    (first : overlap op n u x y) (sep : y ≤ z+1) (second : overlap op n u z w) :
    ∃ p, 1 ≤ p ∧ p+2 ≤ w-x ∧ op u p = n := by
  obtain ⟨i,li,ri,ei⟩ := reset h hu first
  obtain ⟨j,lj,rj,ej⟩ := reset h hu second
  have lt : u < n := lt_trans first.2.2.1 first.2.2.2.1
  have wn := second.2.1
  exact ⟨j-i,by omega,by omega,repeat_gap h hu lt (by omega) (by omega) (by omega) (ei.trans ej.symm)⟩

#print axioms double_reset
end OMA.S_mo_214358
