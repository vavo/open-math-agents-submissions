import Lift
import Mathlib.Data.Nat.Find

namespace OMA.S_mo_214358
variable {n d : ℕ} {op small : ℕ → ℕ → ℕ} {r : ℕ → ℕ} (h : IsBadLaver n op)
    (s : IsBadLaver d small) (q : Projection n d op small r)

def fresh (n : ℕ) (op : ℕ → ℕ → ℕ) (x j : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < j → op x i < n

include h
theorem first_rank {x : ℕ} (hx : 1 ≤ x) (xn : x < n) {a : ℕ} (ha : valid n a) :
    ∃ j, valid n j ∧ op x j = op x a ∧ fresh n op x j := by
  classical
  have hit : ∃ j, valid n j ∧ op x j = op x a := ⟨a,ha,rfl⟩
  let j := Nat.find hit
  have spec : valid n j ∧ op x j = op x a := Nat.find_spec hit
  refine ⟨j,spec.1,spec.2,?_⟩
  intro i hi ij
  have jn := spec.1.2
  apply lt_of_le_of_ne (above h x hx xn i hi (by omega)).2
  intro e
  have eq := shift_column h hx xn hi (by omega) e (dvd_refl i)
    (by omega : 1 ≤ j-i) (by omega)
  rw [Nat.add_sub_of_le ij.le,spec.2] at eq
  have le : j ≤ j-i := Nat.find_min' hit ⟨⟨by omega,by omega⟩,eq.symm⟩
  omega

include s q
theorem rank_lt {x : ℕ} (hx : 1 ≤ x) (xn : x < n)
    (exactTop : ∀ a, valid n a → r (op x a) = d → op x a = n)
    (j : ℕ) (jn : j ≤ n) (f : fresh n op x j) :
    ∀ i, 1 ≤ i → i < j → op x i < op x j ∧ r (op x i) < r (op x j) := by
  induction j with
  | zero => intro i hi ij; omega
  | succ j ih =>
    intro i hi ij
    have pos : 1 ≤ j := by omega
    have prev := f j pos (by omega)
    have v := inside h (show valid n x from ⟨hx,xn.le⟩) (show valid n j from ⟨pos,by omega⟩)
    have u : valid n (x+1) := ⟨by omega,by omega⟩
    have l := q.validR _ v
    have t := q.validR _ u
    have lt := lt_of_le_of_ne l.2 (fun e => (Nat.ne_of_lt prev) (exactTop j ⟨pos,by omega⟩ e))
    have step : op x j < op x (j+1) ∧ r (op x j) < r (op x (j+1)) := by
      rw [next h hx xn pos (by omega),q.hom _ _ v u]
      exact ⟨(above h _ v.1 prev _ u.1 u.2).1,(above s _ l.1 lt _ t.1 t.2).1⟩
    by_cases e : i = j
    · exact e.symm ▸ step
    obtain ⟨a,b⟩ := ih (by omega) (fun k hk kj => f k hk (by omega)) i hi (by omega)
    exact ⟨lt_trans a step.1,lt_trans b step.2⟩

theorem exact_order {x : ℕ} (hx : 1 ≤ x) (xn : x < n)
    (exactTop : ∀ a, valid n a → r (op x a) = d → op x a = n) : ordered n op r x := by
  intro a b ha hb le
  obtain ⟨i,vi,ei,fi⟩ := first_rank h hx xn ha
  obtain ⟨j,vj,ej,fj⟩ := first_rank h hx xn hb
  rw [← ei,← ej] at le ⊢
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (rank_lt h s q hx xn exactTop j vj.2 fj i vi.1 lt).1.le
  · rw [eq]
  · exact (Nat.not_le_of_gt (rank_lt h s q hx xn exactTop i vi.2 fi j vj.1 gt).2 le).elim

#print axioms exact_order
end OMA.S_mo_214358
