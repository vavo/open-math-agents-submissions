import Blocks
namespace Blocks

theorem comparison {b : ℕ} (h : b%4=1) :
    let m := 6*b+1
    (∀ u, 1≤u → u≤(3*m-1)/2 → 0≤P (3*m) u) ↔
    ∀ t≤3*b, P m (4*b+t) ≤ P m (2*b+t) ∧ P m (4*b+t+1) ≤ P m (2*b+t) := by
  dsimp only
  constructor
  · intro pos t ht
    have a : 0 ≤ P (3*(6*b+1)) (3*t) := by
      by_cases v : t=0
      · rw [v,mul_zero,zero]
      · exact pos _ (by omega) (by omega)
    have c := pos (3*t+1) (by omega) (by omega)
    rw [full h] at a
    rw [part h] at c
    exact ⟨sub_nonneg.mp a, sub_nonneg.mp c⟩
  intro cmp u _ ub
  have g (t : ℕ) (t0 : t≤3*b) : 0≤P (3*(6*b+1)) (3*t) := by
    rw [full h]
    exact sub_nonneg.mpr (cmp t t0).1
  obtain ⟨t,ht,eq⟩ : ∃ t≤3*b, u=3*t ∨ u=3*t+1 ∨ u=3*t+2 :=
    ⟨u/3,by omega, by omega⟩
  rcases eq with rfl|rfl|rfl
  · exact g t ht
  · rw [part h]
    exact sub_nonneg.mpr (cmp t ht).2
  · have w := g (t+1) (by omega)
    rw [show 3*(t+1)=3*t+2+1 by omega,sum_next,(block h t).2.2,add_zero] at w
    exact w

lemma periodic {b : ℕ} (h : b%4=1) (t : ℕ) : P (6*b+1) (6*b+1+t)=P (6*b+1) t := by
  induction t with
  | zero =>
    have w := mirror h 0 (by omega)
    have z : C (6*b+1) (6*b+1) = 0 := by
      rw [C,jacobiSym.mod_left,Int.emod_self,jacobiSym.zero_left (by omega)]
    rw [add_zero,sum_next,z,add_zero]
    simpa using w
  | succ t ih =>
    have d : C (6*b+1) (6*b+1+t+1)=C (6*b+1) (t+1) := by
      apply jacobiSym.mod_left'
      rw [add_assoc (6*b+1),Nat.cast_add (6*b+1),Int.add_emod_left]
    rw [← add_assoc,sum_next,d,ih,sum_next _ t]

theorem interlace {b : ℕ} (h : b%4=1) :
    let m := 6*b+1
    (∀ u, 1≤u → u≤(3*m-1)/2 → 0≤P (3*m) u) →
    ∀ t≤b, P m t ≤ P m (2*b-t) ∧ P m (2*b-t) ≤ P m (2*b+t) := by
  intro m pos t ht
  have g := (comparison h).mp pos
  have x := (g (2*b+t) (by omega)).2
  have y := (g t (by omega)).1
  have z := mirror h (2*b-t) (by omega)
  rw [show 6*b-(2*b-t)=4*b+t by omega] at z
  rw [show 4*b+(2*b+t)+1=6*b+1+t by omega,periodic h,
    show 2*b+(2*b+t)=4*b+t by omega,z] at x
  rw [z] at y
  exact ⟨x,y⟩

#print axioms comparison
#print axioms interlace
end Blocks
