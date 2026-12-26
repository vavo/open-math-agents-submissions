import Growth
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ}

theorem escape (h : IsZorach T) (m H B : ℕ) :
    ∃ v ≥ B, m < T (v+1) 0 ∧ ¬ Near T m H v := by
  obtain ⟨A,t⟩ := beyond h (10*m)
  let N := B+A+3
  let s := N+2*(H+5)
  let q := 100*(m+1)+7056*66*(2^s)^2
  let d := 2^q
  let V := N+2*d*(H+5)
  have d0 : q < d := Nat.lt_two_pow_self
  have top : V ≤ 2^(s+q) := by
    rw [pow_add]
    have e : s < 2^s := Nat.lt_two_pow_self
    have u : N ≤ N*d := by simpa using Nat.mul_le_mul_left N (show 1 ≤ d by omega)
    apply le_trans _ (Nat.mul_le_mul_right d e.le)
    unfold V s
    nlinarith
  by_contra! no
  have tail : ∀ i, N ≤ i → i ≤ V → 10*m < T (i-1) 0 := by
    intro i hi _
    exact t _ (by unfold N at hi;omega)
  have hits : ∀ i, N ≤ i → i ≤ V → Near T m H i := by
    intro i hi _
    unfold N at hi
    have := t (i+1) (by omega)
    exact no i (by omega) (by omega)
  have r := cubic h (by unfold N;omega : 3 ≤ N) tail hits
    (fun i hi => growth h (hi.trans top)) d (by unfold q at d0;omega) le_rfl
  have c : d ≤ 7056*66*(2^s)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2 from Nat.pow_pos (show 0 < d by omega))
    rw [pow_add] at r
    change d^3 ≤ 7056*(66*(2^s*d)^2) at r
    nlinarith only [r]
  unfold q at d0
  omega
#print axioms escape
end OMA.S_oeis_a035312
