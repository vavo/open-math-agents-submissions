import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace OMA.S_oeis_a336344

/-- The number of elements of the continued fraction of a/b (Euclidean algorithm). -/
def cfLen (a b : ℕ) : ℕ :=
  match b with
  | 0 => 0
  | b + 1 => cfLen (b + 1) (a % (b + 1)) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)
end OMA.S_oeis_a336344
open OMA.S_oeis_a336344
