import Cost
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Prod

namespace OMA.S_oeis_a396607

open Nat (fib)

def bits : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | 1,x,_ => decide (x=0)
  | n+2,x,i =>
    if x < fib (n+3) then
      if i = 0 then true else bits (n+1) x (i-1)
    else
      if i = 0 then false else if i = 1 then true else bits n (x-fib (n+3)) (i-2)

lemma no_pair (n x i : ℕ) (h : i+1 < n) :
    bits n x i = true ∨ bits n x (i+1) = true := by
  induction n using Nat.strong_induction_on generalizing x i with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | n+2 =>
      by_cases g : x < fib (n+3)
      · by_cases z : i = 0
        · simp [bits,g,z]
        · have e := ih (n+1) (by omega) x (i-1) (by omega)
          rw [show i-1+1 = i by omega] at e
          simpa [bits,g,z] using e
      · by_cases z : i ≤ 1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp z with rfl|rfl <;> simp [bits,g]
        · have e := ih n (by omega) (x-fib (n+3)) (i-2) (by omega)
          rw [bits,bits,if_neg g,if_neg g,if_neg (by omega),if_neg (by omega),
            if_neg (by omega),if_neg (by omega),show i+1-2 = i-2+1 by omega]
          exact e

lemma same_bits (n x y : ℕ) (a : x < fib (n+2)) (b : y < fib (n+2))
    (e : ∀ i < n, bits n x i = bits n y i) : x = y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    match n with
    | 0 =>
      change x < 1 at a
      change y < 1 at b
      omega
    | 1 =>
      change x < 2 at a
      change y < 2 at b
      have z := e 0 (by omega)
      simp [bits] at z
      omega
    | n+2 =>
      rw [Nat.fib_add_two] at a b
      change x < fib (n+2) + fib (n+3) at a
      change y < fib (n+2) + fib (n+3) at b
      have z := e 0 (by omega)
      by_cases u : x < fib (n+3) <;> by_cases v : y < fib (n+3)
      · apply ih (n+1) (by omega) x y u v
        intro i hi
        simpa [bits,u,v] using e (i+1) (by omega)
      · simp [bits,u,v] at z
      · simp [bits,u,v] at z
      · have r := ih n (by omega) (x-fib (n+3)) (y-fib (n+3)) (by omega) (by omega)
          (fun i hi => by simpa [bits,u,v] using e (i+2) (by omega))
        omega

def interlace (n x y : ℕ) :=
  Nat.ofBits (n:=2*n) fun i => if i.val%2=0 then bits n x (i.val/2) else bits n y (i.val/2)

lemma dense (n x y i : ℕ) (h : i+2 < 2*n) :
    (interlace n x y).testBit i = true ∨ (interlace n x y).testBit (i+2) = true := by
  unfold interlace
  rw [Nat.testBit_ofBits_lt _ i (by omega), Nat.testBit_ofBits_lt _ _ h]
  simp only
  rw [show (i+2)%2 = i%2 by omega,show (i+2)/2=i/2+1 by omega]
  by_cases e : i%2=0
  · simpa only [if_pos e] using no_pair n x (i/2) (by omega)
  · simpa only [if_neg e] using no_pair n y (i/2) (by omega)

lemma interlace_inj (n : ℕ) :
    Function.Injective (fun p : Fin (fib (n+2)) × Fin (fib (n+2)) =>
      interlace n p.1.val p.2.val) := by
  intro p q e
  have aux (j : ℕ) (h : j < 2*n) := congrArg (fun z : ℕ => z.testBit j) e
  apply Prod.ext
  · apply Fin.ext
    apply same_bits n _ _ p.1.isLt q.1.isLt
    intro i h
    have eq := aux (2*i) (by omega)
    simp [interlace,Nat.testBit_ofBits_lt _ (2*i) (by omega : 2*i < 2*n)] at eq
    exact eq
  · apply Fin.ext
    apply same_bits n _ _ p.2.isLt q.2.isLt
    intro i h
    have eq := aux (2*i+1) (by omega)
    simp [interlace,Nat.testBit_ofBits_lt _ (2*i+1) (by omega : 2*i+1 < 2*n),
      show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega] at eq
    exact eq

#print axioms dense
#print axioms interlace_inj
end OMA.S_oeis_a396607
