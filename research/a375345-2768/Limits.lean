import E2
import Mathlib.Data.Nat.Factorial.Basic

namespace OMA.S_oeis_a375345

lemma flat_test {R k : ℕ} (safe : ∀ i ≤ k, Nat.gcd (3*R+1) (R+i) = 1)
    (a m u : ℕ) (repr : R = a+m*u) (l i : ℕ) (b : i+l ≤ k) :
    viable (a+i) m (3*i+1) l = true := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [viable,Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    refine ⟨1,List.mem_range.mpr (by omega),?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨rfl,one_dvd _,by simp,?_⟩,?_⟩
    · let c := Nat.gcd (3*i+1+1) (Nat.gcd (a+i+1) m)
      have v : c ∣ R+(i+1) := by
        rw [show R+(i+1) = a+i+1+m*u by omega]
        exact Nat.dvd_add (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
          (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) u)
      have t : c ∣ 3*R+1 := by
        rw [show 3*R+1 = 3*(R+(i+1))-(3*i+1+1) by omega]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right v _) (Nat.gcd_dvd_left _ _)
      have h := Nat.dvd_gcd t v
      rw [safe (i+1) (by omega)] at h
      exact h
    · rw [show 3*i+1+1+2 = 3*(i+1)+1 by omega, Nat.add_assoc a]
      exact ih _ (by omega)

theorem flat_windows (k N : ℕ) :
    ∃ R > N+k, (3*R+1)%2 = 1 ∧ ¬ Nat.Prime (3*R+1) ∧
      (∀ i ≤ k, Nat.gcd (3*R+1) (R+i) = 1 ∧ Nat.gcd (3*R+1) (R-i) = 1) ∧
      (∀ a m u, R = a+m*u → viable a m 1 k = true) := by
  let K := (3*k+N+4).factorial
  let R := K*(3*K+2)
  have big : 3*k+N+4 ≤ K := Nat.self_le_factorial _
  have larg : K*2 ≤ R := Nat.mul_le_mul_left K (by omega : 2 ≤ 3*K+2)
  have mult : ∀ d, 0 < d → d ≤ 3*k+N+4 → d ∣ R := fun d p h =>
    dvd_mul_of_dvd_left (Nat.dvd_factorial p h) _
  have ev := mult 2 (by omega) (by omega)
  have aux (r d : ℕ) (h : d ∣ R) (e : Nat.gcd (3*R+1) r ∣ d) :
      Nat.gcd (3*R+1) r = 1 := by
    apply Nat.eq_one_of_dvd_one
    have sub := Nat.dvd_sub (Nat.gcd_dvd_left (3*R+1) r)
      (dvd_mul_of_dvd_right (dvd_trans e h) 3)
    simpa using sub
  have both (i : ℕ) (b : i ≤ k) :
      Nat.gcd (3*R+1) (R+i) = 1 ∧ Nat.gcd (3*R+1) (R-i) = 1 := by
    constructor
    · cases i with
      | zero => simp
      | succ j =>
        apply aux _ (3*j+2) (mult _ (by omega) (by omega))
        rw [show 3*j+2 = 3*(R+(j+1))-(3*R+1) by omega]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
          (Nat.gcd_dvd_left _ _)
    · apply aux _ (3*i+1) (mult _ (by omega) (by omega))
      rw [show 3*i+1 = 3*R+1-3*(R-i) by omega]
      exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  refine ⟨R,by omega,by omega,?_,both,?_⟩
  · apply Nat.not_prime_of_dvd_of_lt (m:=3*K+1) _ (by omega) (by omega)
    refine ⟨3*K+1,?_⟩
    change 3*(K*(3*K+2))+1 = _
    rw [← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  · intro a m u h
    exact flat_test (fun i b => (both i b).1) a m u h k 0 (by omega)

#print axioms flat_windows
end OMA.S_oeis_a375345
