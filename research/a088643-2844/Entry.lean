import Descent
namespace Orbit
open PrimeWalk

theorem entry (short : ShortPrimes) (n : ℕ) (hn : 3 ≤ n) :
    let p := peak n
    let q := Nat.findGreatest Nat.Prime (p-1)
    let b := p-n
    let g := p-q
    let k := (n-b)/g+1
    1 ≤ n-g*k ∧ n-g*k < b ∧
      Hit n (2*k) (n-g*k) (Mark n b g k) ∧
      ∀ z, Mark n b g k z → b ≤ z ∧ z ≤ n := by
  obtain ⟨x,y,hx,xp,lt,yp,hi⟩ := twoPrimes short hn
  let p := peak n
  let q := Nat.findGreatest Nat.Prime (p-1)
  have y1 : y ≤ 2*n-1 := by omega
  have hp : p.Prime := Nat.findGreatest_spec y1 yp
  have yp' : y ≤ p := Nat.le_findGreatest y1 yp
  have x1 : x ≤ p-1 := by omega
  have hq : q.Prime := Nat.findGreatest_spec x1 xp
  have xq : x ≤ q := Nat.le_findGreatest x1 xp
  have q1 : q ≤ p-1 := Nat.findGreatest_le (P:=Nat.Prime) _
  have p1 : p ≤ 2*n-1 := Nat.findGreatest_le (P:=Nat.Prime) _
  exact exits (p:=p) (q:=q) hp hq
    (fun s pr hs => Nat.le_findGreatest (by omega : s ≤ 2*n-1) pr)
    (fun s pr hs => Nat.le_findGreatest (by omega : s ≤ p-1) pr)
    hn (by omega) (by omega) (by omega)
end Orbit
#print axioms Orbit.entry
