import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Sort
import Mathlib.Logic.Function.Iterate
namespace OMA.S_oeis_a004000

/-- The number whose decimal digits are those of `n` in reverse order. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- Sort the decimal digits of `n` increasingly (most significant digit smallest). -/
def sortDigits (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (((Nat.digits 10 n).mergeSort (fun x y => decide (x ≤ y))).reverse)

/-- One RATS step. -/
def rats (n : ℕ) : ℕ := sortDigits (n + rev n)

end OMA.S_oeis_a004000
