import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs

namespace Ray

def Walk (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ,
    IsLeast {k : ℕ | (∀ i ≤ n, a i ≠ k) ∧ ∃ s : ℕ, k * a n = s ^ 2 + 1} (a (n + 1))

theorem step {a : ℕ → ℕ} (ha : Walk a) {i c r : ℕ}
    (recAt : ∀ j ≤ i, a j ≤ a i) (up : a i < a (i+1))
    (hc : c*a i = r^2 + 1)
    (least : ∀ d t : ℕ, d*a i = t^2+1 → c ≤ d) :
    a (i+1) = a i + c + 2*r ∧ c*a (i+1) = (r+c)^2+1 := by
  have pos : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hc; omega)
  have hx : 0 < a i := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hc; omega)
  have bound : a (i+1) ≤ a i + c + 2*r := by
    apply (ha.2 i).2
    refine ⟨fun j hj => ?_,a i + r,?_⟩
    · have := recAt j hj
      omega
    · nlinarith
  obtain ⟨s, hs⟩ := (ha.2 i).1.2
  have hle : a i ≤ s := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (a i) up, Nat.pow_le_pow_left h 2]
  let t := s-a i
  have hst : s = a i + t := by omega
  have he : a (i+1) * a i = (a i + 2*t)*a i + (t^2+1) := by rw [hs,hst];ring
  have hlt : a i + 2*t < a (i+1) := by
    by_contra! h
    have := Nat.mul_le_mul_right (a i) h
    omega
  let d := a (i+1) - (a i + 2*t)
  have hd : d*a i = t^2+1 := by unfold d;rw [Nat.sub_mul, he];omega
  have hcd := least d t hd
  have hrt : r ≤ t := by
    by_contra! h
    have := Nat.mul_le_mul_right (a i) hcd
    nlinarith
  have eq : a (i+1) = a i + c + 2*r := by omega
  exact ⟨eq, by rw [eq];nlinarith⟩

end Ray
