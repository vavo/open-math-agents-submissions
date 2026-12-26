import Count
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
namespace Ledger

/-- Compare a maximizing selector w to the selector v which produced w*j.
The parameter L is larger than the binary logarithm of every eligible denominator. -/
theorem peak {w v d e j m L : ℕ} (hw : 0 < w) (hd : 0 < d)
    (hv : 0 < v) (hdiv : v ∣ w*j) (he : w*d = v*e)
    (hc : Nat.Coprime j d) (hl : Nat.log 2 d < L)
    (near : 4*L*m < 4*L*j+m)
    (best : w*j*(L+Nat.log 2 e) ≤ w*m*(L+Nat.log 2 d)) :
    v = w := by
  have hvw : v ∣ w := by
    have ht := Nat.dvd_gcd hdiv (show v ∣ w*d by rw [he]; exact dvd_mul_right _ _)
    rwa [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] at ht
  obtain ⟨g,hg⟩ := hvw
  have heg : e = d*g := by
    apply Nat.eq_of_mul_eq_mul_left hv
    rw [← he,hg]
    ring
  have hgp : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg; omega)
  by_cases h : g = 1
  · simpa [h] using hg.symm
  have he' : Nat.log 2 d + 1 ≤ Nat.log 2 e := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) hd.ne', heg]
    exact Nat.log_mono_right (Nat.mul_le_mul_left d (by omega))
  have hb : j*(L+Nat.log 2 d+1) ≤ m*(L+Nat.log 2 d) := by
    rw [mul_assoc,mul_assoc w m] at best
    exact (Nat.mul_le_mul_left j (by omega : L+Nat.log 2 d+1 ≤ L+Nat.log 2 e)).trans
      ((Nat.mul_le_mul_left_iff hw).mp best)
  have hj : 0 < j := by
    have hml : m ≤ 4*L*m := Nat.le_mul_of_pos_left _ (by omega)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at near
    omega
  by_cases hjm : m ≤ j
  · have ht := hb.trans (Nat.mul_le_mul_right _ hjm)
    rw [mul_add,mul_one] at ht
    omega
  have ht := Nat.mul_le_mul_right (m-j) (by omega : L+Nat.log 2 d+1 ≤ 4*L)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm (L+_+1),Nat.mul_comm (L+_+1) j] at ht
  rw [mul_add m _ 1,mul_one] at ht
  omega
#print axioms peak
end Ledger
