import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith

namespace Carry
open Nat

theorem unique (a b : List ℕ) (len : a.length = b.length)
    (digits : ∀ x ∈ b, x < 10)
    (low : ofDigits 10 a = ofDigits 10 b)
    (high : ofDigits 10 a.reverse = ofDigits 10 b.reverse) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at len
    | cons y b =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [ofDigits_reverse_cons, ofDigits_reverse_cons, len] at high
      rw [ofDigits_cons, ofDigits_cons] at low
      have dy := digits y (by simp)
      have db : ∀ d ∈ b, d < 10 := fun d hd => digits d (by simp [hd])
      have bound : ofDigits 10 b.reverse < 10 ^ b.length := by
        have hlen : b.reverse.length = b.length := List.length_reverse
        rw [← hlen]
        exact ofDigits_lt_base_pow_length (by decide) (fun d hd => db d (by simpa using hd))
      have xy : x ≤ y := by
        by_contra! h
        have := Nat.mul_le_mul_left (10 ^ b.length) (show y + 1 ≤ x by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have : x = y := by omega
      subst x
      congr 1
      exact ih b len db (by omega) (by omega)

theorem noCarry (t : ℕ) (c : List ℕ)
    (len : c.length = (Nat.digits 10 t).length)
    (raw : c.reverse = c) (val : ofDigits 10 c = t)
    (pal : (Nat.digits 10 t).reverse = Nat.digits 10 t) :
    c = Nat.digits 10 t := by
  apply unique c _ len (fun _ h => digits_lt_base (by decide) h)
  · rw [val, ofDigits_digits]
  · rw [raw, pal, val, ofDigits_digits]

end Carry
