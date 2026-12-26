import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
namespace OMA.S_oeis_a399903

def sumPrefix (rows : ℕ → ℕ → ℕ) (r c : ℕ) : ℕ :=
  (Finset.range c).sum (rows r)

def Available (rows : ℕ → ℕ → ℕ) (r value : ℕ) : Prop :=
  ∀ i < r, ∀ c : ℕ, 0 < c → sumPrefix rows i c ≠ value

def Fresh (row : ℕ → ℕ) (c x : ℕ) : Prop :=
  0 < x ∧ ∀ j < c, row j ≠ x

def Helper (rows : ℕ → ℕ → ℕ) (r c k x : ℕ) : Prop :=
  Fresh (rows r) c x ∧ x ≠ k ∧
    Available rows r (sumPrefix rows r c + x) ∧
    Available rows r (sumPrefix rows r c + x + k)

def IsConstruction (rows cuts : ℕ → ℕ → ℕ) : Prop :=
  (∀ r, cuts r 0 = 0) ∧
    ∀ r b : ℕ, let c := cuts r b
      ∃ k, IsLeast {x | Fresh (rows r) c x} k ∧
        (Available rows r (sumPrefix rows r c + k) →
          rows r c = k ∧ cuts r (b + 1) = c + 1) ∧
        (¬ Available rows r (sumPrefix rows r c + k) →
          IsLeast {x | Helper rows r c k x} (rows r c) ∧
            rows r (c + 1) = k ∧ cuts r (b + 1) = c + 2)

end OMA.S_oeis_a399903
