import Escape
namespace Late
open OMA.S_oeis_a362373
variable {f : ℕ → ℕ} {k n i t d : ℕ}

theorem forces (hf : IsA362373 f) (u : Fresh f (t+1)) (v : f t = t+1+k) :
    ∃ j ≤ t+1, f j = k := by
  by_contra no
  have guard : t+1 ≤ f (t+1-1) ∧ ∀ j < t+1, f j ≠ f (t+1-1) - (t+1) := by
    rw [Nat.add_sub_cancel,v,Nat.add_sub_cancel_left]
    exact ⟨by omega, fun j hj h => no ⟨j,hj.le,h⟩⟩
  have h := (hf.2 (t+1) (by omega)).2 u
  rw [if_pos guard,Nat.add_sub_cancel,v,Nat.add_sub_cancel_left] at h
  exact no ⟨_,le_rfl,h⟩

theorem pair (hf : IsA362373 f) {j : ℕ} (p : i < j) (q : j < t)
    (hits : ∀ l < t, f l = t ↔ l = i ∨ l = j) :
    f t = i+j := by
  have h := (hf.2 t (by omega)).1 ⟨i, by omega, (hits i (by omega)).mpr (.inl rfl)⟩
  have E : (Finset.range t).filter (fun v => f v = t) = {i,j} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    by_cases lt : l < t
    · rw [hits l lt]
      tauto
    · omega
  rw [E,Finset.sum_pair p.ne] at h
  exact h

theorem lift (hf : IsA362373 f) (q : i+4 < t) (shift : t+d = 2*i-1) (ip : 0 < i)
    (hits : ∀ l < t, f l = t ↔ l = i ∨ l = i+4) :
    f t = t+(d+5) ∧ (Fresh f (t+1) → ∃ j ≤ t+1, f j = d+4) := by
  have p := pair hf (by omega : i < i+4) q hits
  exact ⟨by omega,fun u => forces hf u (by omega)⟩
#print axioms lift
end Late
