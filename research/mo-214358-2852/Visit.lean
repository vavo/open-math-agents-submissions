import Mathlib.Order.Interval.Finset.Nat

namespace OMA.S_mo_214358
def IsBadLaver (n : ℕ) (op : ℕ → ℕ → ℕ) : Prop :=
  (∀ x ∈ Finset.Icc 1 n, op n x = x) ∧
  (∀ x ∈ Finset.Icc 1 n, op x 1 = x % n + 1) ∧
  ∀ x ∈ Finset.Icc 1 n, ∀ y ∈ Finset.Icc 1 n, y < n → op x (y + 1) = op (op x y) (op x 1)

variable {n : ℕ} {op : ℕ → ℕ → ℕ} (h : IsBadLaver n op)
include h

theorem one {x : ℕ} (hx : 1 ≤ x) (xn : x < n) : op x 1 = x+1 := by
  rw [h.2.1 x (Finset.mem_Icc.mpr ⟨hx,xn.le⟩), Nat.mod_eq_of_lt xn]

theorem next {x j : ℕ} (hx : 1 ≤ x) (xn : x < n) (hj : 1 ≤ j) (jn : j < n) :
    op x (j+1) = op (op x j) (x+1) := by
  rw [h.2.2 x (Finset.mem_Icc.mpr ⟨hx,xn.le⟩) j (Finset.mem_Icc.mpr ⟨hj,jn.le⟩) jn,
    one h hx xn]

theorem above (x : ℕ) (hx : 1 ≤ x) (xn : x < n) :
    ∀ j, 1 ≤ j → j ≤ n → x < op x j ∧ op x j ≤ n := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro _ jn
    by_cases z : j = 0
    · subst j
      rw [one h hx xn]
      omega
    obtain ⟨lo,hi⟩ := ih (by omega) (by omega)
    rw [next h hx xn (by omega) (by omega)]
    by_cases last : op x j = n
    · rw [last,h.1 (x+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
      omega
    obtain ⟨l,u⟩ := above (op x j) (by omega) (by omega) (x+1) (by omega) (by omega)
    exact ⟨lt_trans lo l,u⟩
termination_by n-x
decreasing_by omega

def visits (op : ℕ → ℕ → ℕ) (n x v : ℕ) : Prop :=
  ∃ j, 1 ≤ j ∧ j ≤ n ∧ op x j = v

theorem parent {x v : ℕ} (hx : 1 ≤ x) (gap : x+1 < v) (vn : v ≤ n)
    (hit : visits op n x v) :
    ∃ u, x < u ∧ u < v ∧ visits op n x u ∧ op u (x+1) = v := by
  obtain ⟨j,hj,jn,e⟩ := hit
  cases j with
  | zero => omega
  | succ j =>
    by_cases z : j = 0
    · subst j
      rw [one h hx (by omega)] at e
      omega
    rw [next h hx (by omega) (by omega) (by omega)] at e
    obtain ⟨lo,hi⟩ := above h x hx (by omega) j (by omega) (by omega)
    have strict : op x j < n := by
      by_contra bad
      rw [show op x j = n by omega,h.1 (x+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)] at e
      omega
    have l := (above h (op x j) (by omega) strict (x+1) (by omega) (by omega)).1
    exact ⟨op x j,lo,by omega,⟨j,by omega,by omega,rfl⟩,e⟩

theorem gate (x v : ℕ) (hx : 1 ≤ x) (gap : x+1 < v) (vn : v ≤ n)
    (hit : visits op n x v) :
    ∃ b, x ≤ b ∧ b < v-1 ∧ visits op n b (v-1) ∧ op (v-1) (b+1) = op (v-1) 1 := by
  obtain ⟨u,lo,hi,prev,eq⟩ := parent h hx gap vn hit
  by_cases root : u = v-1
  · subst u
    refine ⟨x,le_rfl,lo,prev,?_⟩
    rw [eq,one h (by omega) (by omega)]
    omega
  obtain ⟨b,l,hb,r,s⟩ := gate u v (by omega) (by omega) vn ⟨x+1,by omega,by omega,eq⟩
  exact ⟨b,by omega,hb,r,s⟩
termination_by v-x
decreasing_by omega

#print axioms gate
end OMA.S_mo_214358
