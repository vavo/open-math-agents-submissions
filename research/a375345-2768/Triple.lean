import Incoming

namespace OMA.S_oeis_a375345

theorem triple {n j r : ℕ} (hj : j < n) (clock : n-(j+1) = r)
    (hr : 1 < r) (eq : total n j = 3*r) :
    (r%30 = 3 ∨ r%30 = 13) ∧
    ((r = 3 ∧ n = 5) ∨
      (2 ≤ j ∧ jump n (j-2) = 5 ∧ total n (j-2) + 4 = 3*r ∧ jump n (j-1) = 1)) := by
  have odd : r%2 = 1 := by
    have z := (run (n:=n) (Nat.zero_le j) (by omega)).2
    rw [b] at z
    unfold total at eq
    omega
  have factor : 3 ∣ total n j := by rw [eq]; exact dvd_mul_right _ _
  rcases last_event hj with no|⟨i,l,g,h⟩
  · have gap := flat_gap (Nat.zero_le j) hj (by decide : 1<3) no.symm factor
    have st : total n 0 = n+(n-1) := rfl
    rw [Nat.sub_zero,clock] at gap
    have : r = 3 ∨ r = 5 := by omega
    rcases this with a|a <;> subst r <;> omega
  have after := h (i+1) (by omega) l
  have gap := flat_gap l hj (by decide : 1<3) after factor
  have st := step_total (by omega : i+1 < n)
  rw [after,eq] at st
  have dvT : jump n i ∣ 3*r+1 := by
    rw [st]; exact Nat.dvd_add (divides n i) (dvd_refl _)
  have dvR : jump n i ∣ r+(j-i) := by
    rw [show r+(j-i) = n-(i+1) by omega]
    exact Nat.gcd_dvd_right _ _
  have resid : jump n i ∣ 3*(j-i)-1 := by
    rw [show 3*(j-i)-1 = 3*(r+(j-i))-(3*r+1) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right dvR _) dvT
  have q := Nat.le_of_dvd (by omega : 0 < 3*(j-i)-1) resid
  have par : jump n i % 2 = 1 := by
    by_contra ev
    have mult := dvd_trans (by omega : 2 ∣ jump n i) (divides n i)
    have z := (run (n:=n) (Nat.zero_le i) (by omega)).2
    rw [b] at z
    unfold total at mult
    omega
  have five : jump n i = 5 ∧ j-i = 2 := by
    have options : jump n i = 3 ∨ jump n i = 5 ∨ jump n i = 7 := by omega
    rcases options with a|a|a <;> rw [a] at resid <;> omega
  rw [five.1] at dvR
  have u := step_total (by omega : j-1+1 < n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j),h (j-1) (by omega) (by omega)] at u
  rw [show j - 2 = i by omega]
  omega

#print axioms triple
end OMA.S_oeis_a375345
