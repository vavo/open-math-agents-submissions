import First
namespace Gap

def calcW (m : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | d+1, n =>
    let z := calcW m d (n/2)
    let a := z.1
    let b := z.2
    let r := a*a+b*b
    let i := a*b+b*a+b*b
    if n%2=0 then (r%m,i%m) else (i%m,(r+i)%m)

lemma correct (m d n : ℕ) (h : n < 2^d) :
    W m ^ n = ⟨(calcW m d n).1, (calcW m d n).2⟩ := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n=0 by omega,pow_zero]
    simp [calcW]; rfl
  | succ d ih =>
    rw [pow_succ] at h
    have hh := ih (n/2) (by omega)
    rw [calcW]
    split
    · conv_lhs => rw [show n=n/2+n/2 by omega,pow_add,hh]
      ext <;> simp
    · conv_lhs => rw [show n=n/2+n/2+1 by omega,pow_succ,pow_add,hh]
      ext <;> simp [W,QuadraticAlgebra.omega]

lemma calcBad {q : ℕ} (bound : q*(q-1)<2^40) (b : 86*q-4<2^40)
    (v : calcW (q*q) 40 (q*(q-1))=(1,0))
    (w : ¬q*q ∣ (calcW (q*q) 40 (86*q-4)).2+5) :
    W (q*q) ^ (q*(q-1)) = 1 ∧ ¬q*q ∣ Nat.fib (86*q-4)+5 := by
  constructor
  · rw [correct _ _ _ bound, v]
    simp; rfl
  · rw [imHit,correct _ _ _ b,eq_neg_iff_add_eq_zero]
    simpa using mt (ZMod.natCast_eq_zero_iff _ _).mp w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma bad {q : ℕ} (qv : q=179 ∨ q=892559) :
    W (q*q) ^ (q*(q-1)) = 1 ∧ ¬q*q ∣ Nat.fib (86*q-4)+5 := by
  rcases qv with rfl|rfl <;> apply calcBad <;> decide +kernel

#print axioms bad
end Gap
