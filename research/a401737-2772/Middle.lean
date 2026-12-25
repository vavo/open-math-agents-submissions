import Escape
namespace Escape
variable {T : ℕ → ℕ → ℕ}

def Triple (T : ℕ → ℕ → ℕ) (x y c d : ℕ) : Prop :=
  0<d ∧ d≤x ∧ d≤y ∧ T (x-d) y=c ∧ T x (y-d)=c ∧ T (x-d) (y-d)=c

lemma lower (h : Good T) {x y c : ℕ} (hc : c<T x y) : ∃ d, Triple T x y c d := by
  by_contra hn
  exact (not_le.mpr hc) ((h x y).2 hn)

/-- Every low-colour witness for every cell of this whole block has large
side length and starts strictly past the prescribed initial strip. -/
theorem middle (h : Good T) (a b k M : ℕ) (hb : 0<b) :
    ∃ u v : ℕ, u<v ∧ ∀ i j : ℕ, i≤M → j≤M →
      let x := a+b*u+i
      let y := a+b*v+j
      x<y ∧ k ≤ T x y ∧ ∀ c<k, (∃ d, Triple T x y c d) ∧
        ∀ d, Triple T x y c d → M<d ∧ M<x-d := by
  let L := b*(M+1)
  have hL : M<L := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_mul_of_pos_left _ hb)
  obtain ⟨u,v,hv,g⟩ := blocks h a b k (4*L) hb
  refine ⟨u+(M+1),u+(M+1)+v+(M+1),by omega,?_⟩
  intro i j hi hj
  let x := a+b*u+(L+i)
  let y := a+b*u+b*v+(L+L+j)
  have ex : a+b*(u+(M+1))+i=x := by unfold x L;ring
  have ey : a+b*(u+(M+1)+v+(M+1))+j=y := by unfold y L;ring
  dsimp only
  rw [ex,ey]
  have hxy : x<y := by unfold x y; omega
  have hz : k ≤ T x y := (g (L+i) (L+L+j) (by omega) (by omega)).1
  refine ⟨hxy,hz,?_⟩
  intro c hc
  refine ⟨lower h (lt_of_lt_of_le hc hz),?_⟩
  rintro d ⟨_,hd,_,h₁,h₂,_⟩
  constructor
  · by_contra! he
    have hh : k ≤ T (x-d) y := by
      rw [show x-d=a+b*u+(L+i-d) by unfold x; omega]
      exact (g _ (L+L+j) (by omega) (by omega)).1
    omega
  · by_contra! he
    let s := x-d+(L+j-i)
    have hh : k ≤ T x (y-d) := by
      rw [show y-d=b*v+s by unfold s x y at *; omega]
      exact (g (L+i) s (by omega) (by unfold s; omega)).2
    omega

#print axioms middle
end Escape
