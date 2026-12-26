import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases

namespace OMA.S_oeis_a162180
def AdjacentDivisors (m d e : ℕ) : Prop :=
  d ∣ m ∧ e ∣ m ∧ d < e ∧
    ¬ ∃ z : ℕ, z ∣ m ∧ d < z ∧ z < e

theorem rebound {s q h : ℕ} (pos : 0 < s)
    (a : AdjacentDivisors (s*h) s q) (big : s*s < q) (gap : s+1 < q) :
    AdjacentDivisors ((s+1)*h) (s+1) q := by
  have bound : ∀ t : ℕ, t ∣ s*h → t < q → t ≤ s :=
    fun t ht lt => Nat.le_of_not_gt fun gt => a.2.2.2 ⟨t,ht,gt,lt⟩
  have prime : q.Prime := by
    by_contra hn
    obtain ⟨u,v,hu,hv,he⟩ := (Nat.not_prime_iff_exists_mul_eq (n:=q) (by omega)).mp hn
    have le := Nat.mul_le_mul
      (bound u (dvd_trans ⟨v,he.symm⟩ a.2.1) hu)
      (bound v (dvd_trans ⟨u,(Nat.mul_comm v u).trans he |>.symm⟩ a.2.1) hv)
    omega
  have qh : q ∣ h := (prime.dvd_mul.mp a.2.1).resolve_left
    (fun dv => by have := Nat.le_of_dvd pos dv; omega)
  refine ⟨dvd_mul_right _ _,dvd_mul_of_dvd_right qh _,gap,?_⟩
  rintro ⟨t,dt,gt,lt⟩
  let g := Nat.gcd t h
  have gh : g ∣ h := Nat.gcd_dvd_right _ _
  have gl : g ≤ t := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have gs := bound g (dvd_mul_of_dvd_right gh _) (by omega)
  have sg := bound (s*g) (Nat.mul_dvd_mul_left s gh)
    (lt_of_le_of_lt (Nat.mul_le_mul_left s gs) big)
  have co : t.Coprime h := by
    have g1 : g ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using sg : s*g ≤ s*1) pos
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    change g = 1
    omega
  have := Nat.le_of_dvd (Nat.succ_pos s) (co.dvd_of_dvd_mul_right dt)
  omega
end OMA.S_oeis_a162180

#print axioms OMA.S_oeis_a162180.rebound
