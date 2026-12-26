import Parity
open OMA.S_oeis_a336344
namespace Half

theorem reject (m k : ℕ) (hm : 1 < m) (hk : 0 < k) (h : k < 2*m)
    (u v : ℤ) (up : 0 < u) (hu : u < 2*(m:ℤ)^2)
    (e : (k:ℤ)^2*u = (2*(m:ℤ))^2*v + 1) :
    cfLen ((2*m)^2) (k^2) % 2 = 1 := by
  have vp : 0 ≤ v := by
    by_contra! z
    have : 0 < (k:ℤ)^2*u := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show v ≤ -1 by omega)
      (sq_nonneg (2*(m:ℤ)))]
  have he : k^2*u.toNat = (2*m)^2*v.toNat + 1 := by
    have f : (k:ℤ)^2*(u.toNat:ℤ) = (2*(m:ℤ))^2*(v.toNat:ℤ)+1 := by
      rwa [Int.toNat_of_nonneg vp, Int.toNat_of_nonneg up.le]
    exact_mod_cast f
  have hs : 2*u.toNat < (2*m)^2 := by
    have f : 2*(u.toNat:ℤ) < (2*(m:ℤ))^2 := by
      rw [Int.toNat_of_nonneg up.le]; linarith
    exact_mod_cast f
  exact (flip ((2*m)^2) (k^2) (by nlinarith) (by positivity) (by nlinarith)
    u.toNat v.toNat hs).1 he

theorem shift (m k : ℕ) (hm : 1 < m) (hk : 0 < k) (h : k < 2*m)
    (r d : ℤ) (hh : (k:ℤ) = m + 2*r)
    (eq : (m:ℤ) = 1 + 4*(2*r)^3*d) :
    cfLen ((2*m)^2) (k^2) % 2 = 1 := by
  let t := 2*r
  have eq' : (m:ℤ) = 1 + 4*t^3*d := eq
  have hr : r ≠ 0 := by intro hr; rw [hr] at eq; simp at eq; omega
  have ht : 2 ≤ |t| := by unfold t; rw [le_abs]; omega
  have hp : 0 < (m:ℤ) := by omega
  have bound : |4*d*(2*(m:ℤ)-t*(m+1))| < (m:ℤ)^2 := by
    have I : |2*(m:ℤ)-t*(m+1)| ≤ |t|^3*m := by
      have s : 4*|t| ≤ |t|^3 := by nlinarith [mul_le_mul_of_nonneg_right (show (4:ℤ) ≤ |t|^2 by nlinarith) (abs_nonneg t)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul t, abs_of_pos (show 0 < (m:ℤ)+1 by omega),
          abs_of_pos (show 0 < 2*(m:ℤ) by omega)]
      nlinarith [mul_le_mul_of_nonneg_right s hp.le]
    have J : |4*d| * |t|^3 = (m:ℤ)-1 := by
      rw [← abs_pow, ← abs_mul, show 4*d*t^3 = (m:ℤ)-1 by linarith, abs_of_pos (by omega)]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left I (abs_nonneg _)).trans_lt ?_
    rw [← mul_assoc,J]
    nlinarith
  rw [abs_lt] at bound
  refine reject m k hm hk h ((m:ℤ)^2+4*d*(2*m-t*(m+1)))
    (r*(r+1)+d*((t^3+2-t)*(m+1+2*t)-2)) (by linarith) (by linarith) ?_
  unfold t
  rw [hh, eq]
  ring
#print axioms shift
end Half
