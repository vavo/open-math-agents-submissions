import First
import Layers
open PrimeWalk
namespace Orbit

lemma twoPrimes (short : ShortPrimes) {n : ℕ} (hn : 3 ≤ n) :
    ∃ x y, n ≤ x ∧ Nat.Prime x ∧ x < y ∧ Nat.Prime y ∧ y < 2*n := by
  by_cases low : n < 26
  · have table : ∀ t : Fin 26, 3 ≤ t.val →
        (peak t.val).Prime ∧ peak t.val < 2*t.val ∧
        let r := Nat.findGreatest Nat.Prime (peak t.val-1)
        t.val ≤ r ∧ r.Prime ∧ r < peak t.val := by decide
    obtain ⟨a,b,c,d,e⟩ := table ⟨n,low⟩ hn
    exact ⟨_,_,c,d,e,a,b⟩
  obtain ⟨x,a,b,c⟩ := short n (by omega)
  obtain ⟨y,d,e,f⟩ := short x (by omega)
  exact ⟨x,y,by omega,a,e,d,by omega⟩

lemma exits {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (cap : ∀ s, s.Prime → s < 2*n → s ≤ p)
    (gap : ∀ s, s.Prime → s < p → s ≤ q)
    (hn : 3 ≤ n) (nq : n ≤ q) (qp : q < p) (pn : p < 2*n) :
    let b := p-n
    let g := p-q
    let k := (n-b)/g+1
    1 ≤ n-g*k ∧ n-g*k < b ∧
      Hit n (2*k) (n-g*k) (Mark n b g k) ∧
      ∀ z, Mark n b g k z → b ≤ z ∧ z ≤ n := by
  let b := p-n
  let g := p-q
  let j := (n-b)/g
  have op := hp.eq_two_or_odd
  have oq := hq.eq_two_or_odd
  have bdef : n+b=p := by unfold b;omega
  have gdef : q+g=p := by unfold g;omega
  have pos : 0 < g := by omega
  have odd : g%2=0 := by omega
  have dec : (n-b)%g+g*j=n-b := Nat.mod_add_div _ _
  have rem := Nat.mod_lt (n-b) pos
  have par : (g*j)%2=0 := by rw [Nat.mul_mod,odd,zero_mul];decide
  have l : g*(j+1) < n := by rw [Nat.mul_succ];omega
  have r : b+g*(j+1) ≤ n+g-1 := by rw [Nat.mul_succ];omega
  have low : 1 ≤ n-g*(j+1) ∧ n-g*(j+1) < b := by rw [Nat.mul_succ];omega
  refine ⟨low.1,low.2,first hp hq cap gap bdef gdef pos (by omega) (by omega) odd _ l r,?_⟩
  rintro z ⟨t,h,e⟩
  have le : t ≤ j := Nat.le_of_lt_succ h
  have bound := Nat.mul_le_mul_left g le
  change z=n-g*t ∨ z=b+g*t at e
  change b ≤ z ∧ z ≤ n
  omega
end Orbit
#print axioms Orbit.twoPrimes
#print axioms Orbit.exits
