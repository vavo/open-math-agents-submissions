import Compare
namespace Blocks

theorem shifted {b : ℕ} (h : b%4=1) :
    let m := 6*b+1
    (∀ u, 1≤u → u≤(3*m-1)/2 → 0≤P (3*m) u) →
    ∀ t<b, P m t ≤ P m (2*b-t-1) ∧ P m (2*b-t-1) ≤ P m (2*b+t) := by
  intro m pos t ht
  have g := (comparison h).mp pos
  have x := (g (2*b+t+1) (by omega)).1
  have y := (g t (by omega)).2
  have z := mirror h (2*b-t-1) (by omega)
  rw [show 6*b-(2*b-t-1)=4*b+t+1 by omega] at z
  rw [show 4*b+(2*b+t+1)=6*b+1+t by omega,periodic h,
    show 2*b+(2*b+t+1)=4*b+t+1 by omega,z] at x
  rw [z] at y
  exact ⟨x,y⟩

theorem strict {b : ℕ} (h : b%4=1) :
    let m := 6*b+1
    (∀ u, 1≤u → u≤(3*m-1)/2 → 0≤P (3*m) u) →
    ∀ t<b, Nat.Coprime (2*b-t) m → 0 < P (3*m) (6*b-3*t) := by
  intro m pos t ht cop
  have a := interlace h pos t ht.le
  have c := shifted h pos t ht
  have v : (↑(2*b-t) : ℤ).gcd ((6*b+1 : ℕ) : ℤ)=1 := by
    simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast] using cop.gcd_eq_one
  have w := jacobiSym.eq_one_or_neg_one v
  change C (6*b+1) (2*b-t)=1 ∨ C (6*b+1) (2*b-t)= -1 at w
  have d := sum_next (6*b+1) (2*b-t-1)
  rw [show 2*b-t-1+1=2*b-t by omega] at d
  have y := mirror h (2*b+t) (by omega)
  rw [show 6*b-(2*b+t)=2*b+(2*b-t) by omega] at y
  have u := mirror h t (by omega)
  rw [show 6*b-t=4*b+(2*b-t) by omega] at u
  unfold m
  rw [show 6*b-3*t=3*(2*b-t) by omega,full h,y,u]
  omega

#print axioms strict
end Blocks
