import Band
open OMA.S_oeis_a336344
namespace Half

theorem reciprocal (m k : ℕ) (hm : 1 < m) (hk : 0 < k) (h : k < 2*m)
    (om : Odd m) (ok : Odd k) (a t : ℤ) (oa : Odd a)
    (rel : (k:ℤ)*t = 1+a*m)
    (size : (2*|a|+1)*t^2 < (m:ℤ)) :
    cfLen ((2*m)^2) (k^2) % 2 = 1 := by
  obtain ⟨y,ey⟩ := om
  obtain ⟨w,ew⟩ := ok
  obtain ⟨z,ez⟩ := oa
  have hp : 1 ≤ (m:ℤ) := by omega
  have b : |t^2*(1-2*a*m)| < (m:ℤ)^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    have ht : |1-2*a*m| ≤ (2*|a|+1)*(m:ℤ) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),
          abs_of_pos (show 0 < (m:ℤ) by omega)]
      linarith
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg t)).trans_lt ?_
    linarith [mul_lt_mul_of_pos_right size (show 0 < (m:ℤ) by omega)]
  rw [abs_lt] at b
  refine reject m k hm hk h ((m:ℤ)^2+t^2*(1-2*a*m))
    ((w:ℤ)*(w+1)-3*z*(z+1)-y*a^3-z*(a^2+a+1)-1)
    (by linarith) (by linarith) ?_
  rw [mul_add, ← mul_assoc _ (t^2), ← mul_pow (k:ℤ) t, rel, ey, ew, ez]
  push_cast
  ring
#print axioms reciprocal
end Half
