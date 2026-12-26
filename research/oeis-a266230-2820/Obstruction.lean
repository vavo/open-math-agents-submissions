import Parameter
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace Sun

theorem restrict (m s w k : ℤ) (t q : ℚ)
    (hs : (s : ℚ) = t^2 + q)
    (hm : 4*(m : ℚ) = q*(k : ℚ)^2)
    (hw : 3*(w : ℚ)^2 = (2*k-q)*t^2 + (k : ℚ)^2-q^2) :
    3*k^2*(w^2+k^2) = (2*k^3-4*m)*(s+2*k) := by
  suffices h : 3*(k : ℚ)^2*((w : ℚ)^2+(k : ℚ)^2) =
      (2*(k : ℚ)^3-4*(m : ℚ))*((s : ℚ)+2*(k : ℚ)) by exact_mod_cast h
  linear_combination -(k : ℚ)^2*(2*k-q)*hs + ((s : ℚ)+2*k)*hm + (k : ℚ)^2*hw

theorem obstruction (m s w k : ℤ)
    (h : 3*k^2*(w^2+k^2) = (2*k^3-4*m)*(s+2*k))
    {p : ℕ} [Fact p.Prime] (hd : (p : ℤ) ∣ 2*k^3-4*m)
    (hn : ¬ (p : ℤ) ∣ 3*k) : p % 4 ≠ 3 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have hne : ((3*k : ℤ) : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hn
  have eq := congrArg (fun x : ℤ => (x : ZMod p)) h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_ofNat] at hz hne eq
  rw [hz,zero_mul] at eq
  have nk : (k : ZMod p) ≠ 0 := right_ne_zero_of_mul hne
  have n : (3 : ZMod p) * k^2 ≠ 0 := mul_ne_zero (left_ne_zero_of_mul hne) (pow_ne_zero 2 nk)
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' nk (eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp eq).resolve_left n))

#print axioms restrict
#print axioms obstruction
end Sun
