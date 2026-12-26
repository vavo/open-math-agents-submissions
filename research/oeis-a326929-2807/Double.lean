import Init

namespace Carry

def conflict (x y h u v : Nat) : Bool :=
  let low := (x*x+x+1)*((y+1)/2)*67 % 100
  let l := 10*(low%10)+low/10
  let z := 6*(if u>1 then 121 else 1)*(if v>1 then 11 else 1)
  let fits := fun w : Nat => decide (u*v*h*w < 10*z*(l+1) ∧
    u*v*(h+1)*w*10 ≥ 97*z*l)
  fits 1 || fits 10

def possible (a b c d f : Nat) : Bool :=
  let q := 1+2*f
  let x := 1+10*a+100*b
  let y := q+10*c+100*d
  let j := 2*a*q+c
  let k := (a*a+2*b)*q+2*a*c+d
  let h := 100*q+10*j+k
  decide ((1+a*a+b*b)*max q (max c d) ≤ 9 ∧ j ≤ 9 ∧ k ≤ 9) &&
    (conflict x y h 1 1 ||
     (x == 11 && conflict x y h 133 1) ||
     (y == 11 && conflict x y h 1 12) ||
     (x == 11 && y == 11 && conflict x y h 133 12))

set_option maxHeartbeats 1000000 in
theorem doubleTable : ∀ a b : Fin 3, ∀ c d : Fin 5, ∀ f : Fin 2,
    possible a.val b.val c.val d.val f.val = false := by
  decide +kernel

end Carry
