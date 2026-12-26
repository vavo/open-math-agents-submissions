import OneHole
import Mathlib.NumberTheory.Bertrand

namespace PrimeWalk

def ShortPrimes := ∀ t : ℕ, 25 < t → ∃ q : ℕ, q.Prime ∧ t < q ∧ 5*q < 6*t

def peak (n : ℕ) := Nat.findGreatest Nat.Prime (2*n-1)

private theorem small :
    ∀ n y : Fin 26, 2 ≤ n.val → y.val ≤ n.val → 1 < y.val →
      y.val % 2 ≠ n.val % 2 → peak n.val ≤ n.val + y.val →
      ∃ v : Fin 26, 1 ≤ v.val ∧ v.val + n.val < peak n.val ∧ (y.val+v.val).Prime := by
  decide

private theorem low :
    ∀ y : Fin 26, 1 < y.val → ∃ v : Fin 7, 1 ≤ v.val ∧ (y.val+v.val).Prime := by
  decide

-- Adapted from topPrime_spec in upstream A088643.R3.
theorem layerBound (short : ShortPrimes) : Layers := by
  intro n hn
  let p := peak n
  let h := p-n-1
  obtain ⟨w,hw,hnw,hw2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have parity := hw.eq_two_or_odd
  have hwbound : w ≤ 2*n-1 := by omega
  have hp : p.Prime := Nat.findGreatest_spec hwbound hw
  have cap (q : ℕ) (hq : q.Prime) (hl : q < 2*n) : q ≤ p :=
    Nat.le_findGreatest (by omega : q ≤ 2*n-1) hq
  have head : w ≤ p := cap w hw (by omega)
  have high : p ≤ 2*n-1 := Nat.findGreatest_le (P:=Nat.Prime) _
  have odd := hp.eq_two_or_odd
  have eh : p = n+h+1 := by unfold h;omega
  refine ⟨p,h,hp,eh,by omega,by omega,cap,?_⟩
  intro y hy hi diff one
  by_cases ns : n < 26
  · obtain ⟨v,lo,le,pr⟩ := small ⟨n,ns⟩ ⟨y,by omega⟩ hn hi one diff
      (show p ≤ n+y by omega)
    change v.val+n < p at le
    exact ⟨v.val,lo,by omega,pr⟩
  obtain ⟨r,rp,r1,r2⟩ := short (n+n/2) (by omega)
  have r3 := cap r rp (by omega)
  by_cases ys : y < 26
  · obtain ⟨v,lo,pr⟩ := low ⟨y,ys⟩ one
    exact ⟨v.val,lo,by omega,pr⟩
  obtain ⟨q,pr,b,c⟩ := short y (by omega)
  exact ⟨q-y,by omega,by omega,by rwa [Nat.add_sub_of_le b.le]⟩

theorem coveredExceptOne (short : ShortPrimes) (n x : ℕ) (par : x%2 = n%2)
    {a : ℕ → ℕ} (A : Stable (strip n x) a) (u : ℕ)
    (mem : u ∈ strip n x) (big : 1 < u) : 0 < a u :=
  oneHole (layerBound short) n x par A u mem big
end PrimeWalk
#print axioms PrimeWalk.coveredExceptOne
