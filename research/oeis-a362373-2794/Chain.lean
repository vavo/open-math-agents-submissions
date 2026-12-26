import Lift
namespace Late
open OMA.S_oeis_a362373
variable {f : ℕ → ℕ} {j r k : ℕ}

/-- A link is witnessed by the exact two preimages of the new index. -/
def Link (f : ℕ → ℕ) (j r : ℕ) : Prop :=
  j < r ∧ f j = r ∧ r+5 < j+r+1 ∧
    ∀ i < j+r+1, f i = j+r+1 ↔ i = r+1 ∨ i = r+5

theorem advance (hf : IsA362373 f) (e : Link f j r) :
    f (j+r+1) = (j+r+1)+(r-j+5) := by
  obtain ⟨lt,_,bd,hits⟩ := e
  have h := pair hf (by omega : r+1 < r+5) bd hits
  omega

theorem obstruction (hf : IsA362373 f) (e : Link f j r)
    (u : Fresh f (j+1)) :
    f (j+1) = r-(j+1) ∧ ∀ i < j+1, f i ≠ r-(j+1) := by
  obtain ⟨lt,eq,_,hits⟩ := e
  have h := (hf.2 (j+1) (by omega)).2 u
  rw [Nat.add_sub_cancel, eq] at h
  split at h
  · rename_i guard
    exact ⟨h,guard.2⟩
  · have either := (hits (j+1) (by omega)).mp (by omega)
    omega

theorem chain (hf : IsA362373 f) (e : Link f j r)
    (e' : Link f (j+r+1) (j+r+1+(r-j+5))) (u : Fresh f (j+r+1+1)) :
    f (j+r+1+1) = r-j+4 ∧ ∀ i < j+r+1+1, f i ≠ r-j+4 := by
  have h := obstruction hf e' u
  rw [show j+r+1+(r-j+5) - (j+r+1+1) = r-j+4 by omega] at h
  exact h
#print axioms advance
#print axioms obstruction
#print axioms chain
end Late
