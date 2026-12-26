import Constant
namespace OMA.S_mse_1022617

lemma gap_varies (c N : ℕ) (h : ∀ i ≥ N, row 1 i = some c) : False := by
  have affine (k : ℕ) : Nat.nth Nat.Prime (N+k) = Nat.nth Nat.Prime N + k*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      have eq := first_value (N+k)
      unfold val at eq
      rw [h _ (by omega),Option.getD_some] at eq
      have l : Nat.nth Nat.Prime (N+k) < Nat.nth Nat.Prime (N+k+1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      rw [← Nat.add_assoc,Nat.succ_mul]
      omega
  let p := Nat.nth Nat.Prime N
  have pp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime N
  have qq : (Nat.nth Nat.Prime (N+p)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have dv : p ∣ Nat.nth Nat.Prime (N+p) := by
    rw [affine]
    exact dvd_add dvd_rfl (dvd_mul_right ..)
  have gt : p < Nat.nth Nat.Prime (N+p) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (Nat.lt_add_of_pos_right pp.pos)
  exact gt.ne ((Nat.prime_dvd_prime_iff_eq pp qq).mp dv)

theorem varies (sc : Scales) (r : ℕ) : ∀ c N, (∀ i ≥ N, row (r+1) i = some c) → False := by
  induction r with
  | zero => exact gap_varies
  | succ r ih =>
    intro c N h
    have e := no_constant sc r h
    rw [e,advance (r+1)] at h
    obtain ⟨c',N',h'⟩ := backwards (full (r+1)) ⟨N,h⟩
    exact ih c' N' h'

theorem later (sc : Scales) (r N : ℕ) :
    ∃ j ≥ N, ∃ v, row (r+1) j = some v ∧ 0 < v := by
  obtain ⟨k,h⟩ := full (r+1)
  by_contra! n
  apply varies sc r 0 (N+k)
  intro i le
  cases e : row (r+1) i with
  | none => exact (h i (by omega) e).elim
  | some v => rw [show v=0 from Nat.eq_zero_of_le_zero (n i (by omega) v e)]
#print axioms later
end OMA.S_mse_1022617
