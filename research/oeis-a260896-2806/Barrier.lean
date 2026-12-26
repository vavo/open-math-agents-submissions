import Init

namespace PellBarrier

def norm (a b : Nat) := (a*a - 2*(b*b)) + (2*(b*b) - a*a)
def traceHalf (a b : Nat) := a*a + 2*(b*b)

def possible (a b : Nat) : Bool :=
  let s := traceHalf a b
  let g := norm a b
  let q := 2*(g*g)
  let u := s % q
  decide (Nat.gcd a b = 1 ∧ 3 ≤ g ∧ 12*s ≤ 246*g + 2*(g*g) ∧
    24*(g*g) ≤ 12*s + 27*g + 2 ∧ 12 * min u (q-u) ≤ 27*g+2)

theorem table : ∀ a : Fin 17, ∀ b : Fin 12, possible a.val b.val = false := by
  decide +kernel

theorem small (a b : Nat) (prim : Nat.gcd a b = 1)
    (hi : 12 * traceHalf a b ≤ 246 * norm a b + 2 * (norm a b * norm a b))
    (lo : 24 * (norm a b * norm a b) ≤ 12 * traceHalf a b + 27 * norm a b + 2)
    (near : let g := norm a b
            let q := 2*(g*g)
            let u := traceHalf a b % q
            12 * min u (q-u) ≤ 27*g+2) : norm a b ≤ 2 := by
  let g := norm a b
  change 12 * traceHalf a b ≤ 246*g + 2*(g*g) at hi
  change 24*(g*g) ≤ 12 * traceHalf a b + 27*g + 2 at lo
  have bg : g ≤ 12 := by
    apply Classical.byContradiction; intro h
    have h' := Nat.mul_le_mul_right g (show 13 ≤ g by omega)
    omega
  have gg := Nat.mul_le_mul bg bg
  have hs : a*a + 2*(b*b) ≤ 270 := by unfold traceHalf at hi; omega
  have ha : a < 17 := by
    apply Classical.byContradiction; intro h
    have ht : 17 ≤ a := by omega
    have := Nat.mul_le_mul ht ht
    omega
  have hb : b < 12 := by
    apply Classical.byContradiction; intro h
    have ht : 12 ≤ b := by omega
    have := Nat.mul_le_mul ht ht
    omega
  apply Classical.byContradiction; intro h
  have e : possible a b = true := by
    unfold possible
    exact decide_eq_true ⟨prim,by omega,hi,lo,near⟩
  have t : possible a b = false := table ⟨a,ha⟩ ⟨b,hb⟩
  rw [e] at t
  contradiction

#print axioms small
end PellBarrier
