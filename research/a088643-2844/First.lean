import Orbit
namespace Orbit

def Mark (n b g i z : ℕ) := ∃ t < i, z=n-g*t ∨ z=b+g*t

theorem first {n p q b g : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (cap : ∀ s, s.Prime → s < 2*n → s ≤ p)
    (gap : ∀ s, s.Prime → s < p → s ≤ q)
    (sum : n+b=p) (gd : q+g=p) (gp : 0<g) (bp : 0<b)
    (po : p%2=1) (go : g%2=0)
    (k : ℕ) (lo : g*k < n) (hi : b+g*k ≤ n+g-1) :
    Hit n (2*k) (n-g*k) (Mark n b g k) := by
  have even (j : ℕ) : (g*j)%2=0 := by rw [Nat.mul_mod,go,zero_mul];decide
  induction k with
  | zero => refine ⟨[],by simp [OMA.S_oeis_a088643.build],by simp [Mark]⟩
  | succ k ih =>
    have mul := Nat.mul_succ g k
    have ek := even k
    rw [mul] at hi lo ⊢
    have s := ih (by omega) (by omega)
    have m := advance (y:=b+g*k) s (by omega) (by omega) (by
      rintro ⟨j,hj,e⟩
      have := Nat.mul_lt_mul_of_pos_left hj gp
      have := even j
      omega) (by omega) (by rwa [show b+g*k+(n-g*k)=p by omega]) (by
      intro z l u pr
      have := cap _ pr (by omega)
      omega)
    have t := advance (y:=n-(g*k+g)) m (by omega) (by omega) (by
      rintro (⟨j,hj,e⟩|e)
      · have := Nat.mul_lt_mul_of_pos_left hj gp
        have := even j
        omega
      · omega) (by omega) (by rwa [show n-(g*k+g)+(b+g*k)=q by omega]) (by
      intro z l u pr
      have := cap _ pr (by omega)
      by_cases line : z+(b+g*k)=p
      · exact Or.inl (Or.inr (by omega))
      have := gap _ pr (by omega)
      omega)
    apply same t (by omega)
    intro z
    unfold Mark
    constructor
    · rintro ((e|h)|h)
      · obtain ⟨j,hj,r⟩ := e
        exact ⟨j,by omega,r⟩
      · exact ⟨k,by omega,Or.inl h⟩
      · exact ⟨k,by omega,Or.inr h⟩
    · rintro ⟨j,hj,r⟩
      by_cases e : j=k
      · subst j
        exact r.elim (fun h => Or.inl (Or.inr h)) Or.inr
      exact Or.inl (Or.inl ⟨j,by omega,r⟩)
end Orbit
#print axioms Orbit.first
