import Marks
namespace OMA.GreedyQueens
open OMA.S_oeis_a286297

def atY (k : ℕ) (y p : ℤ) := mark k (y+p) p

theorem separate {k : ℕ} {y p u q : ℤ} (m : atY k y p) (n : atY k u q)
    (e : y = u ∨ p = q) : y = u ∧ p = q := by
  by_cases h : u+q < y+p ∨ u+q = y+p ∧ q < p
  · have := unique m n h
    omega
  by_cases h' : y+p < u+q ∨ y+p = u+q ∧ p < q
  · have := unique n m h'
    omega
  omega

def pending (k : ℕ) (y d : ℤ) : Prop :=
  0 < d ∧ (∃ p, d < p ∧ atY k y p) ∧ ∀ v, atY k v d → y < v

inductive Arrow (k : ℕ) (y d : ℤ) : ℤ → ℤ → Prop where
  | row {q : ℤ} (h : d < q) (m : atY k (y+q-d) d) : Arrow k y d y q
  | diag {p : ℤ} (h : d < p) (m : atY k y p) : Arrow k y d (y+2*(p-d)) d

theorem next_unique {k : ℕ} {y d u q v p : ℤ}
    (a : Arrow k y d u q) (b : Arrow k y d v p)
    (hu : pending k u q) (hv : pending k v p) : u = v ∧ q = p := by
  obtain ⟨_,⟨w,hw,m⟩,after⟩ := hu
  obtain ⟨_,⟨z,hz,n⟩,later⟩ := hv
  cases a with
  | row h f =>
    cases b with
    | row h' g => have := separate f g (.inr rfl); omega
    | diag h' g =>
      have := separate m g (.inl rfl)
      have := later _ f
      omega
  | diag h f =>
    cases b with
    | row h' g =>
      have := separate n f (.inl rfl)
      have := after _ g
      omega
    | diag h' g => have := separate f g (.inl rfl); omega

theorem incoming {k : ℕ} {y d : ℤ} (h : pending k y d) :
    a (idx (y+d) d) < k ∨ (∃ q ≤ 0, mark k (y+d) q) ∨
    ∃ u q, pending k u q ∧ Arrow k u q y d ∧ u+q < y+d := by
  obtain ⟨hd,⟨p,hp,m⟩,after⟩ := h
  have hy := m.2.1
  rcases lt_trichotomy (a (idx (y+d) d)) k with l|e|g
  · exact Or.inl l
  · have := after y ⟨by omega,by omega,e⟩
    omega
  obtain ⟨t,q,b,earlier,blocks⟩ := prior (by omega) (by omega) g
  have sep := unique m b (by omega)
  have nb : atY k (t-q) q := by simpa [atY] using b
  have ne : q ≠ d := by
    rintro rfl
    have := after _ nb
    omega
  right
  by_cases small : q < d
  · have eq : t = y+d := by omega
    subst t
    by_cases pos : 0 < q
    · right
      refine ⟨y,q,⟨pos,⟨p,by omega,m⟩,?_⟩,.row small nb,by omega⟩
      intro v nv
      have := separate nb nv (.inr rfl)
      omega
    exact .inl ⟨q,by omega,b⟩
  right
  have ht : t-q+2*(q-d) = y := by omega
  refine ⟨t-q,d,⟨hd,⟨q,by omega,nb⟩,fun v nv => by have := after v nv; omega⟩,?_,by omega⟩
  exact ht ▸ Arrow.diag (show d < q by omega) nb

#print axioms next_unique
#print axioms incoming
end OMA.GreedyQueens
