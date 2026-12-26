import Zorach
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ} (h : IsZorach T)
include h

lemma pascal {n k : ℕ} (b : k ≤ n) : T (n+1) (k+1) = T (n+1) k + T n k := by
  rw [(h (n+1)).2.2 _ (by omega : k+1 ≤ n+1), rowFrom,
      ← (h (n+1)).2.2 k (by omega), Nat.add_sub_cancel]

theorem paired {n k : ℕ} (b : k ≤ n) (x : ℕ) :
    rowFrom T (n+2) x (k+1) = T (n+1) (k+1) ↔ rowFrom T (n+2) x k = T n k := by
  rw [rowFrom, pascal h b, show n+2-1=n+1 by omega,add_comm (T (n+1) k)]
  omega

lemma positive (n k : ℕ) (b : k ≤ n) : 0 < T n k := by
  induction k with
  | zero => exact (h n).1.1
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pascal h (show k ≤ n by omega)]
      exact Nat.add_pos_left (ih (by omega)) _

lemma rowIncreasing (n i j : ℕ) (a : i < j) (b : j ≤ n) : T n i < T n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have lj : T (n+1) i ≤ T (n+1) j := by
        rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with he|hl
        · rw [he]
        · exact (ih hl (by omega)).le
      rw [pascal h (show j ≤ n by omega)]
      have := positive h n j (by omega)
      omega

omit h in
lemma trialLower (n k x : ℕ) (_b : k ≤ n) (hx : 0 < x) :
    T n k < rowFrom T (n+1) x (k+1) := by
  rw [rowFrom, Nat.add_sub_cancel]
  have lo : 0 < rowFrom T (n+1) x k := by
    clear _b
    induction k with
    | zero => exact hx
    | succ k ih => rw [rowFrom];omega
  omega

#print axioms paired
end OMA.S_oeis_a035312
