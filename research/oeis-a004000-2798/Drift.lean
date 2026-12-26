import Base
namespace OMA.S_oeis_a004000

/-- In a repeated LLH pattern with the first low term using only 1 and 2,
n is the length and a the multiplicity of 1. The two transition hypotheses
are the count equations derived on paper, not a digit-level formalization. -/
theorem noLLH (n a : ℕ → ℕ) (bound : ∀ i, a i ≤ n i)
    (lengthStep : ∀ i, n (i+1) = n i + 1)
    (oneStep : ∀ i, a (i+1) + 5*n i = 8*a i + 2) : False := by
  let w (i : ℕ) : ℤ := 49*(a i : ℤ) - 35*n i + 9
  have eight (i : ℕ) : w (i+1) = 8*w i := by
    have h := oneStep i
    have l := lengthStep i
    unfold w
    omega
  have low (i : ℕ) : (i:ℤ)*7+1 ≤ w i ∨ w i ≤ -((i:ℤ)*7+1) := by
    induction i with
    | zero =>
      have rem : w 0 % 7 = 2 := by unfold w; omega
      unfold w at *
      omega
    | succ i ih =>
      rw [eight]
      omega
  have hi (i : ℕ) : 56*(i:ℤ) + 8 ≤ w (i+1) ∨ w (i+1) ≤ -(56*(i:ℤ)+8) := by
    have h := low i
    rw [eight]
    omega
  have len (i : ℕ) : n i = n 0 + i := by
    induction i with
    | zero => simp
    | succ i ih => rw [lengthStep,ih];omega
  let t := 10*n 0+10
  have e := hi t
  have l := len (t+1)
  have b := bound (t+1)
  unfold w at e
  unfold t at *
  omega
end OMA.S_oeis_a004000
#print axioms OMA.S_oeis_a004000.noLLH
