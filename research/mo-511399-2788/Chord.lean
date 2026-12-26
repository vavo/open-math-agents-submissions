import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace Chord

lemma bounds (a b c : ℤ) (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 3 ≤ c) :
    6 ≤ a*b*c ∧ 2*(a+b+c) ≤ a*b*c+6 ∧ 2*(a*b+a*c+b*c) ≤ 3*(a*b*c)+4 := by
  have ab : 2 ≤ a*b := by nlinarith
  have ac : 3 ≤ a*c := by nlinarith
  have bc : 6 ≤ b*c := by nlinarith
  have k := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr bc)
  have h := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
  have j := mul_nonneg (sub_nonneg.mpr ha) h
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]

lemma obstruction (a b c u v : ℤ) (ha : 1 ≤ a) (hb : a < b) (hc : b < c)
    (hu : 1 ≤ u) (hv : u < v) :
    (a*b*c*(u*v)-(a+b+c))^2 ≠ 4*(a*b+a*c+b*c+a*b*c*(u+v)) := by
  obtain ⟨hA,hC,hB⟩ := bounds a b c ha (by omega) (by omega)
  set A := a*b*c
  set B := a*b+a*c+b*c
  set C := a+b+c
  have hs : u+v ≤ u*v+1 := by nlinarith
  have hw : 2 ≤ u*v := by nlinarith
  intro eq
  by_cases h : 3 ≤ u*v
  · set w := u*v
    have h1 : 4*(w+3) ≤ A*(w-1)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg (w-1)), h]
    have h2 : 4*A*(w+3) ≤ (A*w-C)^2 := by
      have p : 0 ≤ A*(w-1) := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ A),
        mul_nonneg (by omega : 0 ≤ A-C) (by nlinarith : 0 ≤ A*w-C+A*(w-1))]
    nlinarith [mul_le_mul_of_nonneg_left hs (by omega : 0 ≤ A)]
  have h2 : u*v = 2 := by omega
  rw [h2] at eq
  by_cases large : 12 ≤ A
  · have hm : (3*A-6)^2 ≤ (2*(A*2-C))^2 := by
      nlinarith [mul_nonneg (by omega : 0 ≤ 2*(A*2-C)-(3*A-6))
        (by omega : 0 ≤ 2*(A*2-C)+(3*A-6))]
    nlinarith [mul_le_mul_of_nonneg_left hs (by omega : 0 ≤ A)]
  have ha' : a = 1 := by
    by_contra! g
    have : 6 ≤ b*c := by nlinarith
    dsimp [A] at large
    have ha2 : 2 ≤ a := by omega
    nlinarith
  subst a
  have hb' : b = 2 := by
    dsimp [A] at large
    by_contra! g
    have : 3 ≤ b := by omega
    nlinarith
  subst b
  have hu' : u = 1 := by omega
  subst u
  have hv' : v = 2 := by omega
  subst v
  dsimp [A,B,C] at *
  have : c ≤ 5 := by omega
  interval_cases c <;> norm_num at eq

lemma noLine (a b c u v d k : ℤ) (ha : 1 ≤ a) (hb : a < b) (hc : b < c)
    (hu : 1 ≤ u) (hv : u < v) (hd : d ≠ 0)
    (pu : (d+k*u)^2 = d^2*((1+a*u)*(1+b*u)*(1+c*u)))
    (pv : (d+k*v)^2 = d^2*((1+a*v)*(1+b*v)*(1+c*v))) : False := by
  let A := a*b*c
  let B := a*b+a*c+b*c
  let C := a+b+c
  have pt (x : ℤ) (hx : x ≠ 0)
      (h : (d+k*x)^2 = d^2*((1+a*x)*(1+b*x)*(1+c*x))) :
      2*d*k+k^2*x = d^2*(C+B*x+A*x^2) := by
    apply mul_left_cancel₀ hx
    dsimp [A,B,C]
    linear_combination h
  have h1 := pt u (by omega) pu
  have h2 := pt v (by omega) pv
  have hs : k^2 = d^2*(B+A*(u+v)) := by
    apply mul_left_cancel₀ (show v-u ≠ 0 by omega)
    linear_combination h2 - h1
  have hi : 2*d*k = d^2*(C-A*(u*v)) := by
    linear_combination h1 - u*hs
  apply obstruction a b c u v ha hb hc hu hv
  change (A*(u*v)-C)^2 = 4*(B+A*(u+v))
  apply mul_left_cancel₀ (pow_ne_zero 4 hd)
  linear_combination -(2*d*k+d^2*(C-A*(u*v)))*hi + 4*d^2*hs
#print axioms noLine
end Chord
