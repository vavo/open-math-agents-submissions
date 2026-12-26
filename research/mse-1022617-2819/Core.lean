import Positive
import Scale
namespace OMA.S_mse_1022617

theorem positive_tail (r N : ℕ) :
    ∃ j ≥ N, ∃ v, row (r+1) j = some v ∧ 0 < v := later scale r N

lemma even_value (r i : ℕ) (hi : 0 < i) : Even (val (row (r+1)) i) := by
  induction r generalizing i with
  | zero =>
    rw [first_value]
    have odd (j : ℕ) (hj : 0 < j) : Odd (Nat.nth Nat.Prime j) := by
      have h : 2 < Nat.nth Nat.Prime j := by have := Nat.add_two_le_nth_prime j;omega
      exact (Nat.prime_nth_prime j).odd_of_ne_two h.ne'
    exact (odd _ (by omega)).tsub_odd (odd i hi)
  | succ r ih =>
    rw [advance (r+1)]
    unfold val
    cases h : nextRow (row (r+1)) i
    · exact ⟨0,rfl⟩
    obtain ⟨j,hj,e,_⟩ := source h
    obtain ⟨u,hu⟩ := ih i hi
    obtain ⟨v,hv⟩ := ih j (by omega)
    simp only [Option.getD_some]
    exact ⟨v-u,by omega⟩

def obstruction_free : Prop := ∀ r j, 0 < j →
    (∀ i, 0 < i → i < j → val (row (r+1)) i = 0) → val (row (r+1)) j ≤ 2

def target : Prop := ∀ r : ℕ, 0 < r → ∃ i : ℕ, row r i = some 1 ∧ ∀ j < i, row r j = none

lemma head_iff : target ↔ ∀ r, row (r+1) 0 = some 1 := by
  constructor
  · intro f r
    obtain ⟨i,e,_⟩ := f (r+1) (by omega)
    cases i with
    | zero => exact e
    | succ i =>
      obtain ⟨v,hv⟩ := even_value r (i+1) (by omega)
      simp [val,e] at hv
      omega
  · rintro f (_|r) h
    · omega
    · exact ⟨0,f r,by intros;omega⟩

lemma point (r : ℕ) (h : row (r+1) 0 = some 1) :
    ∃ j, 0 < j ∧ (∀ i, 0 < i → i < j → val (row (r+1)) i=0) ∧
    0 < val (row (r+1)) j ∧ row (r+2) 0 = some (val (row (r+1)) j - 1) := by
  classical
  obtain ⟨k,hk,v,b,hv⟩ := positive_tail r 1
  have p : ∃ j, 0 < j ∧ ∃ z, row (r+1) j=some z ∧ 1≤z := ⟨k,hk,v,b,hv⟩
  obtain ⟨hj,u,e,hu⟩ := Nat.find_spec p
  refine ⟨Nat.find p,hj,?_,by simp [val,e];omega,?_⟩
  · intro i hi lt
    unfold val
    cases a : row (r+1) i with
    | none => rfl
    | some w =>
      have n := Nat.find_min p lt
      have : w=0 := by by_contra! ne;exact n ⟨hi,w,a,by omega⟩
      simp [this]
  · rw [advance (r+1)]
    unfold nextRow val
    rw [h]
    simp only [dif_pos p,e,Option.map_some,Option.getD_some]

theorem exact_core : target ↔ obstruction_free := by
  rw [head_iff]
  constructor
  · intro g r j hj pre
    obtain ⟨k,hk,low,pos,eq⟩ := point r (g r)
    rw [g (r+1),Option.some.injEq] at eq
    rcases lt_trichotomy j k with h|h|h
    · rw [low j hj h];omega
    · rw [h];omega
    · have := pre k hk h;omega
  · intro g r
    induction r with
    | zero =>
      rw [advance 0]
      exact pick (v:=2) (w:=3) (by change some (Nat.nth Nat.Prime 0) = _;simp)
        (j:=1) (by change some (Nat.nth Nat.Prime 1) = _;simp) (by decide) (by decide) (by intros;omega)
    | succ r ih =>
      obtain ⟨j,hj,low,pos,eq⟩ := point r ih
      have u := g r j hj low
      obtain ⟨v,hv⟩ := even_value r j hj
      rw [eq,show val (row (r+1)) j - 1=1 by omega]
#print axioms positive_tail
#print axioms exact_core
end OMA.S_mse_1022617
