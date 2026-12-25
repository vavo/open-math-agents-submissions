import Triple
namespace OMA.S_oeis_a375345

def viable (a m d : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    decide (d = 0 ∨ (a < d ∧ m ∣ d-a-1)) ||
    (List.range (d+1)).any (fun h =>
      decide (h%2 = 1 ∧ h ∣ d ∧ Nat.gcd h m ∣ a+1 ∧
        Nat.gcd (d+h) (Nat.gcd (a+1) m) ∣ h) &&
      viable (a+1) m (d+h+2) k)

lemma one_back {n i r d : ℕ} (hi : i+1 < n) (clk : n-(i+1+1) = r)
    (eq : total n (i+1) + d = 3*r+2) :
    let h := jump n i
    h%2 = 1 ∧ h ∣ d ∧ Nat.gcd (d+h) (r+1) ∣ h ∧
    total n i + (d+h+2) = 3*(r+1)+2 := by
  have st := step_total hi
  have pr : n-(i+1) = r+1 := by omega
  have dv : jump n i ∣ r+1 := by rw [← pr];exact Nat.gcd_dvd_right _ _
  have dt := divides n i
  have odd : jump n i % 2 = 1 := by
    by_contra ev
    have mult := dvd_trans (by omega : 2 ∣ jump n i) dt
    have z := (run (n:=n) (Nat.zero_le i) (by omega)).2
    rw [b] at z
    unfold total at mult
    omega
  refine ⟨odd,?_,?_,by omega⟩
  · rw [show d = 3*(r+1)-(total n i+jump n i) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right dv _) (Nat.dvd_add dt (dvd_refl _))
  · have u := Nat.gcd_dvd_right (d+jump n i) (r+1)
    have v := Nat.gcd_dvd_left (d+jump n i) (r+1)
    apply Nat.dvd_gcd
    · unfold total at st eq
      rw [show b n i = 2*(r+1)-(d+jump n i) by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right u _) v
    · rwa [pr]

theorem necessary (k : ℕ) {n i a m u d : ℕ} (hi : i < n)
    (clk : n-(i+1) = a + m*u) (eq : total n i + d = 3*(a+m*u)+2) :
    viable a m d k = true := by
  induction k generalizing i a d with
  | zero => rfl
  | succ k ih =>
    rw [viable,Bool.or_eq_true,decide_eq_true_eq]
    cases i with
    | zero =>
      have e : total n 0 = n + (n-1) := rfl
      exact .inl (.inr ⟨by omega,⟨u, by omega⟩⟩)
    | succ i =>
      by_cases hz : d = 0
      · exact .inl (.inl hz)
      obtain ⟨odd,dv,div,back⟩ := one_back hi clk eq
      right
      apply List.any_eq_true.mpr
      refine ⟨jump n i, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) dv)), ?_⟩
      rw [Bool.and_eq_true,decide_eq_true_eq]
      have pr : n-(i+1) = a+1+m*u := by omega
      refine ⟨⟨odd,dv,?_,?_⟩, ih (by omega) pr (by omega)⟩
      · have h : jump n i ∣ a+1+m*u := by rw [← pr];exact Nat.gcd_dvd_right _ _
        have sub := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left _ m) h)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (jump n i) m) u)
        simpa using sub
      · apply dvd_trans _ div
        apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        rw [show a + m*u + 1 = a+1+m*u by omega]
        exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_add (Nat.gcd_dvd_left _ _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _))

set_option maxRecDepth 8000 in
theorem filters :
    viable 8 5 1 2 = false ∧ viable 16 4641 1 5 = false ∧
    viable 133 39585 2 8 = false := by decide +kernel

theorem families {n i : ℕ} (hi : i < n) (u : ℕ) :
    (n-(i+1) = 8+5*u → total n i ≠ 3*(8+5*u)+1) ∧
    (n-(i+1) = 16+4641*u → total n i ≠ 3*(16+4641*u)+1) ∧
    (n-(i+1) = 133+39585*u → total n i ≠ 3*(133+39585*u)) := by
  refine ⟨fun h e => ?_,fun h e => ?_,fun h e => ?_⟩
  · have t := necessary 2 (d:=1) hi h (by omega)
    rw [filters.1] at t
    contradiction
  · have t := necessary 5 (d:=1) hi h (by omega)
    rw [filters.2.1] at t
    contradiction
  · have t := necessary 8 (d:=2) hi h (by omega)
    rw [filters.2.2] at t
    contradiction

#print axioms necessary
#print axioms filters
#print axioms families
end OMA.S_oeis_a375345
