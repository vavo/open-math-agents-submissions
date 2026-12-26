import Compress
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ} {n q : ℕ}

lemma square_exp (q : ℕ) : (3*q+1)^2 ≤ 16*2^q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases b : q ≤ 3
    · rcases (show q=0 ∨ q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [pow_succ 2 p]
    have l : 3 ≤ p := by omega
    nlinarith [ih p (by omega),Nat.mul_le_mul_left p l]

theorem growth (h : IsZorach T) (b : n ≤ 2^q) :
    T n 0 ≤ 66*(2^q)^2 := by
  let K := 3*q+4
  have e : 0 < 2^q := by positivity
  have u : ∀ i ≤ n, T i 0 ≤ 2^K := by
    intro i hi
    have w := Nat.pow_le_pow_left (show i+1 ≤ 2^q*2 by omega) 3
    have z : 2^K = (2^q*2)^3*2 := by
      rw [show K=(q+1)*3+1 by unfold K;omega,pow_succ,pow_mul,pow_succ 2 q]
    rw [z]
    have : 0 < (2^q*2)^3 := by positivity
    have := crude h i
    omega
  have r : K^2 ≤ 32*2^q := by
    have a := square_exp (q+1)
    rw [pow_succ 2 q,show 3*(q+1)+1=K by unfold K;omega] at a
    omega
  have c := Nat.mul_le_mul r b
  have f := compress h u
  have p := Nat.pow_le_pow_left b 2
  nlinarith [Nat.pow_le_pow_left (show 1 ≤ 2^q from e) 2]

theorem beyond (h : IsZorach T) (A : ℕ) : ∃ N, ∀ n ≥ N, A < T n 0 := by
  induction A with
  | zero => exact ⟨0,fun i _ => (h i).1.1⟩
  | succ A ih =>
    obtain ⟨N,t⟩ := ih
    by_cases e : ∃ i, T i 0 = A+1
    · obtain ⟨i,r⟩ := e
      refine ⟨N+i+1,?_⟩
      intro v hv
      have g : T v 0 ≠ T i 0 := (h v).1.2 0 (by omega) i (by omega) 0 (by omega)
      have := t v (by omega)
      omega
    · push Not at e
      exact ⟨N,fun v hv => by have := t v hv;have := e v;omega⟩

#print axioms growth
#print axioms beyond
end OMA.S_oeis_a035312
