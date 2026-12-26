import Transport
open OMA.S_oeis_a336344 OMA.R_oeis_a336344_R3
namespace Families
def Has (x : ℕ) := ∃ y, 1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1 ∧ cfLen (x^2) (y^2) = 2*cfLen x y

structure Entry where
  n : ℕ
  k : ℕ
  p : ℕ
  u : ℕ
  h : ℕ

namespace Entry
def step (e : Entry) := 2*e.u*e.p^2*e.h*(e.h/Nat.gcd (2*e.u*e.p) e.h)^2
def valid (e : Entry) : Bool :=
  decide (1 ≤ e.k ∧ e.k ≤ e.n ∧ Nat.gcd e.n e.k = 1 ∧
    cfLen (e.n^2) (e.k^2) = 2*cfLen e.n e.k ∧
    1 ≤ e.u ∧ e.u ≤ e.p ∧ Nat.gcd e.p e.u = 1 ∧ 0 < e.h ∧
    (e.p*e.k = e.u*e.n+e.h ∨ e.u*e.n = e.p*e.k+e.h) ∧ 3*e.step ≤ e.n)

def reaches (e : Entry) (x : ℕ) := e.n ≤ x ∧ x % e.step = e.n % e.step
theorem sound (e : Entry) (he : e.valid) (x : ℕ) (hx : e.reaches x) : Has x := by
  obtain ⟨a,b,c,d,f,g,h,i,j,l⟩ := of_decide_eq_true he
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hx.1).mp (show Nat.ModEq e.step e.n x from hx.2.symm)
  have xe : x = e.n + e.step*q := by have := hx.1; omega
  rw [xe]
  exact transportAffine a b c d f g h i j l q
end Entry

def Covered (L : List Entry) (x : ℕ) := ∃ e ∈ L, e.reaches x
theorem lift (L : List Entry) (ok : L.all Entry.valid)
    (x : ℕ) (hx : Covered L x) : Has x := by
  obtain ⟨e,he,t⟩ := hx
  exact e.sound (List.all_eq_true.mp ok e he) x t
#print axioms lift
end Families
