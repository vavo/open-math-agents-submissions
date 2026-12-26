import Init

namespace Carry

def flip3 (n : Nat) : Nat := n % 10 * 100 + n / 10 % 10 * 10 + n / 100

def clash (d n j : Nat) : Bool :=
  let front := 1000 * ((5*n*10^j)%d) / d
  let back := 1000 * ((d-n)%d) / d
  decide (n < d ∧ n % 3 ≠ 0 ∧ front = flip3 back)

theorem periods : ∀ n : Fin 27, ∀ j : Fin 3,
    clash 9 n.val j.val = false ∧ clash 27 n.val j.val = false := by
  decide +kernel

def step (s a b x y : Nat) : Prop :=
  (2*y+3*s+a)%10=x ∧ ∃ w : Fin 3, 2*x+3*s+w.val=y+10*b

instance (s a b x y : Nat) : Decidable (step s a b x y) := by
  unfold step
  infer_instance

theorem edges : ∀ x y : Fin 10,
    (step 2 2 0 x.val y.val → x.val = 0) ∧
    (step 1 1 0 x.val y.val → x.val = 0 ∨ (x.val = 2 ∧ y.val = 9)) ∧
    (step 1 2 2 x.val y.val → x.val = 9 ∧ y.val = 2) := by
  decide +kernel
end Carry
