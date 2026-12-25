import Barrier

namespace OMA.S_oeis_a375345

theorem last_event {n j : ℕ} (hj : j < n) :
    total n j = total n 0 ∨ ∃ i, i < j ∧ 1 < jump n i ∧
      ∀ k, i < k → k ≤ j → total n k = total n j := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    by_cases big : 1 < jump n j
    · exact .inr ⟨j, by omega, big, fun k h u => by rw [show k = j+1 by omega]⟩
    have low := lower hj
    have h := step_total hj
    have eq : total n (j+1) = total n j := by omega
    rcases ih (by omega) with a|⟨i,l,v,t⟩
    · exact Or.inl (eq.trans a)
    refine Or.inr ⟨i,by omega,v,fun k hk u => ?_⟩
    by_cases same : k = j+1
    · rw [same]
    exact (t k hk (by omega)).trans eq.symm

theorem flat {n i j : ℕ} (le : i ≤ j) (hj : j < n) :
    total n i ≤ total n j := by
  obtain ⟨h,_⟩ := run le hj
  unfold total
  omega

theorem terminal_cut {n i p : ℕ} (hn : 2 ≤ n) (hp : 1 < p)
    (dv : p ∣ total n (n-1)) (hi : i < n) (same : total n i = total n (n-1)) :
    n-(i+1) < p := by
  by_contra h
  let k := n-p-1
  have l : i ≤ k := by unfold k; omega
  have r : n-(k+1) = p := by unfold k; omega
  have u : k+1 ≤ n-1 := by omega
  have l1 := flat (n:=n) l (by omega)
  have l2 := flat (n:=n) u (by omega)
  have s := step_total (by omega : k+1 < n)
  have pos := lower (by omega : k+1 < n)
  have eq : total n k = total n (n-1) := by omega
  rw [← eq, total,r] at dv
  have pb : p ∣ b n k := by
    simpa using Nat.dvd_sub dv (dvd_refl p)
  have big : p ∣ jump n k := Nat.dvd_gcd pb (by rw [r])
  have := Nat.le_of_dvd pos big
  omega

theorem composite_slope {n : ℕ} (hn : 2 ≤ n) (bad : ¬ (a375345 n).Prime) :
    ∃ i, i+1 < n ∧ 1 < jump n i ∧ 5*(n-(i+1)) < total n i ∧
      total n (i+1) = a375345 n := by
  let A := total n (n-1)
  have e : A = a375345 n := by
    unfold A total a375345
    rw [show n-(n-1+1) = 0 by omega,Nat.add_zero]
  have start : total n 0 = n + (n-1) := by rfl
  have a := flat (n:=n) (Nat.zero_le (n-1)) (by omega)
  have large : 2 ≤ A := by unfold A; omega
  let p := A.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have hp := prime.two_le
  have root : p*p ≤ A := by
    rw [← sq]
    exact Nat.minFac_sq_le_self (by omega) (by rwa [e])
  have cut {i : ℕ} := terminal_cut (i:=i) hn hp (Nat.minFac_dvd A)
  rcases last_event (n:=n) (j:=n-1) (by omega) with no|⟨i,l,g,h⟩
  · have c := cut (by omega : 0 < n) no.symm
    have t := Nat.mul_le_mul (by omega : 2 ≤ p) (by omega : n ≤ p)
    change A = _ at no
    omega
  have after : total n (i+1) = A := h _ (by omega) l
  have last := cut (by omega : i+1<n) after
  have st := step_total (by omega : i+1 < n)
  rw [after] at st
  have gd := Nat.gcd_dvd_right (b n i) (n-(i+1))
  have gi : jump n i ≤ n-(i+1) := Nat.le_of_dvd (by omega) gd
  have cop : p ≠ n-(i+1) := by
    intro he
    have dd : jump n i ∣ A := dvd_trans (by change jump n i ∣ p; rw [he];exact gd) (Nat.minFac_dvd A)
    have dd' : jump n i ∣ A+1 := by rw [st];exact Nat.dvd_add (divides n i) (dvd_refl _)
    have one : jump n i ∣ 1 := by simpa using Nat.dvd_sub dd' dd
    have := Nat.eq_one_of_dvd_one one
    omega
  refine ⟨i,by omega,g,?_,after.trans e⟩
  have p4 : p ≠ 4 := by intro ep; rw [ep] at prime; exact absurd prime (by decide)
  by_cases big : p ≥ 6
  · have v := Nat.mul_le_mul_right p big
    omega
  have v := Nat.mul_le_mul_right p (by omega : 3 ≤ p)
  have w := Nat.mul_le_mul_right p (show 2 ≤ p by omega)
  by_cases h5 : p = 5
  · rw [h5] at root;omega
  have odd := (run (n:=n) (Nat.zero_le i) (by omega)).2
  rw [b] at odd
  have pos := divides n i
  unfold total at *
  have g2 : jump n i = 2 := by omega
  rw [g2] at pos
  omega
#print axioms composite_slope
end OMA.S_oeis_a375345
