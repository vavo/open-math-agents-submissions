import Sparse
import Mathlib.NumberTheory.Chebyshev
namespace OMA.S_mse_1022617

lemma power_bound (e n : ℕ) (hn : 1 ≤ n) (big : (n+1)*(e+1) < 2^e) :
    Nat.nth Nat.Prime n ≤ 2^e := by
  by_contra! lt
  have pc : Nat.primeCounting (2^e) ≤ n :=
    (Nat.monotone_primeCounting' (show 2^e+1 ≤ Nat.nth Nat.Prime n from lt)).trans
      (Nat.primeCounting'_nth_eq n).le
  have h := (Chebyshev.psi_ge (2^e)).trans (Chebyshev.psi_le_primeCounting_mul_log (2^e))
  have t := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have logub : Real.log ((↑((2:ℕ)^e) : ℝ)+1) ≤ (↑(e+1:ℕ) : ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2^e+1 ≤ (2:ℕ)^(e+1) by
      have v : 0 < (2:ℕ)^e := by positivity
      rw [pow_succ];omega)
  have up : (↑(Nat.primeCounting (2^e)) : ℝ)*Real.log (↑((2:ℕ)^e)) ≤
      n*((↑(e+1:ℕ) : ℝ)*Real.log 2) := by
    apply mul_le_mul (by exact_mod_cast pc) _ (Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)) (by positivity)
    exact (Real.log_le_log (by positivity) (by linarith)).trans logub
  have v : ((↑n+1)*↑(e+1:ℕ) : ℝ) < (↑((2:ℕ)^e) : ℝ) := by exact_mod_cast big
  nlinarith only [h,up,logub,mul_lt_mul_of_pos_right v t]

lemma sq_pow (m : ℕ) (l : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, l using Nat.le_induction with
  | base => decide
  | succ m lo ih => rw [pow_succ];nlinarith

lemma scale (d B : ℕ) : ∃ M N : ℕ, 3 ≤ M ∧ 2*M^d+B+B < N ∧
    Nat.nth Nat.Prime N ≤ M*N := by
  let m := 4*(d+B+4)
  let M := 2^m
  let N := M^(d+1)
  let e := m*(d+2)
  have big : 2*(e+1) < M ∧ 2*B+3 < M := by
    have h : m*m ≤ M := sq_pow m (by unfold m;omega)
    unfold e
    have eq : m=4*(d+B+4) := rfl
    constructor <;> nlinarith
  have mp : 3 ≤ M := by omega
  have hp : 0 < M^d := by positivity
  have np : 0 < N := by unfold N;positivity
  have ident : M*N=2^e := by
    unfold N M e
    rw [pow_mul 2 m (d+2),pow_succ (2^m) (d+1),Nat.mul_comm]
  refine ⟨M,N,mp,?_,?_⟩
  · unfold N
    rw [pow_succ]
    nlinarith [big.2]
  · rw [ident]
    apply power_bound e _ np
    rw [← ident]
    nlinarith [Nat.mul_lt_mul_of_pos_right big.1 np]
#print axioms scale
end OMA.S_mse_1022617
