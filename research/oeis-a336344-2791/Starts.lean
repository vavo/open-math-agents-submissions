import Progression
open OMA.S_oeis_a336344
namespace Families

def firsts : ℕ → ℕ → List ℕ → Bool
  | n, b, [] => decide (b ≤ n)
  | n, b, k::ks =>
    decide (1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
       cfLen (n^2) (k^2) = 2*cfLen n k) && firsts (n+M) b ks

theorem starts {n b : ℕ} {ks : List ℕ} (h : firsts n b ks = true) :
    ∀ j : ℕ, n + M*j < b → Has (n + M*j) := by
  induction ks generalizing n with
  | nil =>
    simp [firsts] at h
    intro j hj; omega
  | cons k ks ih =>
    rw [firsts,Bool.and_eq_true] at h
    intro j
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
      intro; exact ⟨k,of_decide_eq_true h.1⟩
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm (M*j), ← Nat.add_assoc]
      exact ih h.2 j

#print axioms starts
end Families
