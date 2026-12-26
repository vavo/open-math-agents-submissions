import Quartic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
namespace Sun

-- The variable sum is s = t² + q. The two cube bases are (s ± w)/2.
theorem parameter (m s w : ℤ) (a t q : ℚ)
    (hs : (s : ℚ) = t^2 + q)
    (hm : 4*(m : ℚ) = q*a^2)
    (hw : 3*(w : ℚ)^2 = (2*a-q)*t^2 + a^2-q^2) :
    ∃ k : ℤ, a = k := by
  have h : a^4+2*a^3*(s : ℚ)-3*a^2*(w : ℚ)^2-4*(m : ℚ)*((s : ℚ)+2*a) = 0 := by
    linear_combination a^2*(2*a-q)*hs - ((s : ℚ)+2*a)*hm - a^2*hw
  let A := a.num
  let B : ℤ := a.den
  have hdiv : (A : ℚ) / (B : ℚ) = a := by simpa [A,B] using a.num_div_den
  have bn : (B : ℚ) ≠ 0 := by exact_mod_cast (show B ≠ 0 from by unfold B; have := a.den_pos; omega)
  have poly : A^4 = B * (-2*A^3*s+3*A^2*B*w^2+4*m*B^2*(B*s+2*A)) := by
    rw [← hdiv] at h
    field_simp at h
    exact_mod_cast (show (A : ℚ)^4 = (B : ℚ)*(-2*A^3*(s : ℚ)+3*A^2*B*(w : ℚ)^2+
      4*(m : ℚ)*B^2*(B*(s : ℚ)+2*A)) by linear_combination h)
  have dvd : a.den ∣ a.num.natAbs^4 := by
    have z := Int.natAbs_dvd_natAbs.mpr (show B ∣ A^4 from ⟨_,poly⟩)
    simpa [B,A,Int.natAbs_pow] using z
  have hd := (a.reduced.pow_left 4).symm.eq_one_of_dvd dvd
  exact ⟨a.num,by simpa [A,B,hd] using hdiv.symm⟩

#print axioms parameter
end Sun
