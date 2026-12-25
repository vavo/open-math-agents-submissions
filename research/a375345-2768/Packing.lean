import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Convert

/-!
# A375345: A gcd-recurrence sequence whose terms are conjectured prime.

Source: https://oeis.org/A375345
Name: `a(n) = b(n, n-1)` where `b(n, m) = b(n, m-1) + gcd(b(n, m-1), n-m)`
for `m > 0` with `b(n, 0) = n`.

Conjecture (Mikhail Kurkov, Aug 12 2024): every term is prime.  Vaclav
Kotesovec reports the conjecture was checked up to `n = 10^6`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces all 62 listed
terms beginning `3, 5, 7, 11, 11, 13, 17, 17, 19, 23, ...`; an independent
primality test found no composite term for `2 <= n <= 30000`.  The body stays
`sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a375345

/-- The auxiliary two-argument recurrence `b(n, m)` from the definition of
`A375345`: `b(n, 0) = n` and `b(n, m+1) = b(n, m) + gcd(b(n, m), n-(m+1))`. -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => n
  | m + 1 =>
      let x := b n m
      x + Nat.gcd x (n - (m + 1))

/-- `a(n)`: the `n`-th term of A375345, obtained by running the auxiliary
recurrence for `n-1` steps starting from `n`. -/
def a375345 (n : ℕ) : ℕ := b n (n - 1)

def jump (n i : ℕ) := Nat.gcd (b n i) (n-(i+1))

theorem step (n i : ℕ) : b n (i+1) = b n i + jump n i := by rfl

lemma run {n i j : ℕ} (h : i ≤ j) (hj : j < n) :
    i + b n j ≥ j + b n i ∧ (b n j + i) % 2 = (b n i + j) % 2 := by
  have par (k : ℕ) (hk : k < n) : (b n k + k) % 2 = n % 2 := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have hh := ih (by omega)
      have g : jump n k % 2 = 1 := by
        by_contra h
        have ev : 2 ∣ jump n k := Nat.dvd_of_mod_eq_zero (by omega)
        have a := dvd_trans ev (Nat.gcd_dvd_left (b n k) (n-(k+1)))
        have c := dvd_trans ev (Nat.gcd_dvd_right (b n k) (n-(k+1)))
        omega
      rw [step]
      omega
  have lower : j + b n i ≤ i + b n j := by
    induction j,h using Nat.le_induction with
    | base => omega
    | succ j h ih =>
      have h1 := ih (by omega)
      have pos : 0 < jump n j := Nat.gcd_pos_of_pos_right _ (by omega)
      rw [step]
      omega
  have hi := par i (by omega)
  have hj' := par j hj
  omega

theorem repeat_gap {n i j p : ℕ} (lt : i < j) (hj : j < n) (hp : 1 < p)
    (hi : p ∣ jump n i) (hr : p ∣ jump n j) :
    i+p ≤ j ∧ b n i + jump n i + (j-i) + p ≤ b n j := by
  have a := dvd_trans hi (Nat.gcd_dvd_left (b n i) (n-(i+1)))
  have c := dvd_trans hi (Nat.gcd_dvd_right (b n i) (n-(i+1)))
  have d := dvd_trans hr (Nat.gcd_dvd_left (b n j) (n-(j+1)))
  have e := dvd_trans hr (Nat.gcd_dvd_right (b n j) (n-(j+1)))
  have dist : p ∣ j-i := by
    convert Nat.dvd_sub c e using 1
    omega
  have pd := Nat.le_of_dvd (by omega : 0 < j-i) dist
  have dv : p ∣ b n (i+1) := by rw [step]; exact Nat.dvd_add a hi
  have z := run (i := i+1) lt hj
  have ne : b n j - b n (i+1) ≠ j-i := by omega
  have nl : b n j - b n (i+1) ≠ j-i-1 := by
    intro h
    have h1 := Nat.dvd_sub d dv
    rw [h] at h1
    have one : p ∣ 1 := by
      convert Nat.dvd_sub dist h1 using 1
      omega
    exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one one)
  have bd := Nat.le_of_dvd (by omega : 0 < b n j - b n (i+1) - (j-i))
    (Nat.dvd_sub (Nat.dvd_sub d dv) dist)
  rw [step] at bd
  omega
#print axioms repeat_gap
end OMA.S_oeis_a375345
