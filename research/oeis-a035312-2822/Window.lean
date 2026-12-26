import Pair
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ} (h : IsZorach T)
include h

/-- Propagate a strict bound on adjacent sums to every higher column. -/
lemma interlace (d r : ℕ) (base : ∀ i, r ≤ i → T (i+d) 0 < T i 1)
    (patch : ∀ k, k+1 ≤ r → T (r+d) k < T r (k+1))
    (n k : ℕ) (nr : r ≤ n) (b : k+1 ≤ n) :
    T (n+d) k < T n (k+1) := by
  induction k generalizing n with
  | zero => exact base n nr
  | succ k ih =>
    by_cases e : n=r
    · subst n;exact patch _ b
    cases n with
    | zero => omega
    | succ n =>
      have a := ih (n+1) nr (by omega)
      have c := ih n (by omega) (by omega)
      rw [show n+1+d=n+d+1 by omega, pascal h (show k ≤ n+d by omega),
          pascal h (show k+1 ≤ n by omega)]
      rw [show n+1+d=n+d+1 by omega] at a
      exact Nat.add_lt_add a c

/-- Every earlier start lies below the sum of the latest two starts. -/
def Guard (T : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ r ≤ n, ∀ i < r, T i 0 < T r 1

lemma behind {n : ℕ} (g : Guard T n) (r i k : ℕ) (rn : r ≤ n) (ir : i < r)
    (ki : k ≤ i) : T i k < T r (k+1) := by
  induction k generalizing r i with
  | zero => exact g r rn i ir
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases i with
      | zero => omega
      | succ i =>
        have a := ih (r+1) (i+1) rn ir (by omega)
        have b := ih r i (by omega) (by omega) (by omega)
        rw [pascal h (show k ≤ i by omega), pascal h (show k+1 ≤ r by omega)]
        exact Nat.add_lt_add a b

theorem trialBound {n x : ℕ} (g : Guard T n)
    (first : ∀ i ≤ n, T i 0 < x + T n 0)
    (k i : ℕ) (hin : i ≤ n) (ki : k ≤ i) :
    T i k < rowFrom T (n+1) x (k+1) := by
  induction k generalizing i with
  | zero => simpa [rowFrom] using first i hin
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [pascal h (show k ≤ i by omega), rowFrom, Nat.add_sub_cancel]
      exact Nat.add_lt_add (ih _ hin (by omega)) (behind h g n i k le_rfl (by omega) (by omega))

#print axioms interlace
#print axioms trialBound
end OMA.S_oeis_a035312
