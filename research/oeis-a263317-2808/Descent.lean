import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace SquareRatio

def f (q : ℕ) := q*q+q+1

theorem onlyOnce {p q : ℕ} (lt : q < p) (hq : 0 < q) : ¬ p*p ∣ f q := by
  intro h
  have hle := Nat.le_of_dvd (show 0 < f q by unfold f; omega) h
  unfold f at hle
  nlinarith

theorem uniqueSmaller {p q r : ℕ} (hp : p.Prime) (hp1 : p%3=1)
    (hq : q.Prime) (hr : r.Prime)
    (qmod : q%3 ≠ 2) (rmod : r%3 ≠ 2)
    (qlt : q < p) (rlt : r < p)
    (hqf : p ∣ f q) (hrf : p ∣ f r) : q = r := by
  wlog le : r ≤ q generalizing q r
  · exact (this hr hq rmod qmod rlt qlt hrf hqf (by omega)).symm
  have he : f q = f r + (q-r)*(q+r+1) := by
    unfold f
    have e := Nat.sub_add_cancel le
    nlinarith [congrArg (fun x : ℕ => x*(q+r+1)) e]
  rw [he, Nat.dvd_add_right hrf] at hqf
  rcases hp.dvd_mul.mp hqf with h|h
  · by_contra ne
    have := Nat.le_of_dvd (show 0 < q-r by omega) h
    omega
  · have size := Nat.le_of_dvd (show 0 < q+r+1 by omega) h
    have sum : q+r+1=p := by
      obtain ⟨k,hk⟩ := h
      by_cases k2 : k ≥ 2
      · have := Nat.mul_le_mul_left p k2
        omega
      have : k=1 := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · simp [h0] at hk
        · omega
      simpa [this] using hk
    have q3 : q = 3 := (hq.dvd_iff_eq (by decide)).mp
      (Nat.dvd_of_mod_eq_zero (by omega))
    have r3 : r = 3 := (hr.dvd_iff_eq (by decide)).mp
      (Nat.dvd_of_mod_eq_zero (by omega))
    omega
end SquareRatio
