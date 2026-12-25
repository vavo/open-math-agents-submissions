import Slope
import Mathlib.Data.Nat.Find
namespace OMA.S_oeis_a375345

theorem entry {n j : ℕ} (hn : 2 ≤ n) (hj : j < n)
    (reach : 5*(n-(j+1)) ≤ total n j) :
    ∃ i, i ≤ j ∧ 5*(n-(i+1)) ≤ total n i ∧ total n i < 5*(n-(i+1))+5 ∧
      (∀ k, k < i → total n k < 5*(n-(k+1))) := by
  classical
  let ok (i : ℕ) := 5*(n-(i+1)) ≤ total n i
  have exists' : ∃ i, ok i := ⟨j,reach⟩
  let i := Nat.find exists'
  have hi : ok i := Nat.find_spec exists'
  have le : i ≤ j := Nat.find_min' exists' reach
  have prior (k : ℕ) (l : k < i) : total n k < 5*(n-(k+1)) := by
    exact Nat.lt_of_not_ge (Nat.find_min exists' l)
  refine ⟨i,le,hi,?_,prior⟩
  have non : i ≠ 0 := by
    intro bad
    have init : total n 0 = n + (n-1) := rfl
    unfold ok at hi
    rw [bad,init] at hi
    omega
  have p := prior (i-1) (by omega)
  have d : jump n (i-1) ∣ 5*(n-(i-1+1)) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have bd := Nat.le_of_dvd (Nat.sub_pos_of_lt p) (Nat.dvd_sub d (divides n (i-1)))
  have eq := step_total (by omega : i-1+1 < n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at eq
  omega

theorem via_window (safe : ∀ n : ℕ, 2 ≤ n → ∀ i < n,
    5*(n-(i+1)) ≤ total n i → total n i < 5*(n-(i+1))+5 →
    (total n i).Prime) : ∀ n : ℕ, 2 ≤ n → (a375345 n).Prime := by
  intro n hn
  by_contra bad
  obtain ⟨j,hj,gj,big,_⟩ := composite_slope hn bad
  obtain ⟨i,le,lo,hi,_⟩ := entry hn (by omega : j < n) big.le
  have pr := safe n hn i (by omega) lo hi
  have fixed (k : ℕ) (l : i ≤ k) (u : k < n) : total n k = total n i := by
    induction k,l using Nat.le_induction with
    | base => rfl
    | succ k l ih =>
      have e := ih (by omega)
      have div := divides n k
      rw [e] at div
      have sm : jump n k ≤ n-(k+1) :=
        Nat.le_of_dvd (by omega : 0 < n-(k+1)) (Nat.gcd_dvd_right _ _)
      have s := step_total u
      rcases (Nat.dvd_prime pr).mp div with a|a <;> omega
  have s := step_total hj
  have f := fixed j le (by omega)
  have g := fixed (j+1) (by omega) hj
  omega
#print axioms entry
#print axioms via_window
end OMA.S_oeis_a375345
