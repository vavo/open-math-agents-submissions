import Middle
import Mathlib.Data.Finset.Lattice.Fold
namespace Escape
open Combinatorics

lemma boundedCorners (κ : Type) [Finite κ] :
    ∃ R : ℕ, ∀ f : ℕ → ℕ → κ, ∃ u v d : ℕ, 0<d ∧ u≤R ∧ v+d≤R ∧
      f u (v+d) = f (u+d) (v+d) ∧ f u (v+d) = f (u+d) v ∧
      f u (v+d) = f u (v+d+d) ∧ f u (v+d) = f (u+d) (v+d+d) := by
  classical
  let α := Fin 2 × Fin 3
  obtain ⟨ι,inst,line⟩ := Line.exists_mono_in_high_dimension α κ
  let E (g : α → ℕ) (w : ι → α) := ∑ i, g (w i)
  let X := E (fun p => p.1.val)
  let Y := E (fun p => p.2.val)
  let R := Finset.univ.sup (fun w => X w + Y w)
  refine ⟨R,?_⟩
  intro f
  obtain ⟨l,c,hc⟩ := line (fun w => f (X w) (Y w))
  let s := Finset.univ.filter (fun i => l.idxFun i = none)
  let d := s.card
  have hd : 0<d := by
    obtain ⟨i,hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [s,hi]⟩
  let z : α := (0,0)
  let u := X (l z)
  let v := Y (l z)
  have shift (g : α → ℕ) (hg : g z = 0) (p : α) : E g (l p)=E g (l z)+d*g p := by
    have t (i : ι) : g (l p i) = g (l z i) + if i ∈ s then g p else 0 := by
      cases hi : l.idxFun i with
      | none => simp [s,Line.coe_apply,hi,hg]
      | some q => simp [s,Line.coe_apply,hi]
    unfold E
    simp_rw [t]
    rw [Finset.sum_add_distrib,← Finset.sum_filter]
    simp [d]
  have mono (p : α) : f (u+d*p.1.val) (v+d*p.2.val) = c := by
    have e := hc p
    change f (E (fun p => p.1.val) (l p)) (E (fun p => p.2.val) (l p)) = c at e
    rw [shift (fun p => p.1.val) rfl,shift (fun p => p.2.val) rfl] at e
    exact e
  have b : u+(v+d)≤R := by
    have t : X (l (0,1)) + Y (l (0,1)) ≤ R := Finset.le_sup
      (f:=fun w => X w + Y w) (Finset.mem_univ _)
    unfold X Y at t
    rw [shift (fun p => p.1.val) rfl,shift (fun p => p.2.val) rfl] at t
    simpa [u,v,X,Y] using t
  have a₀ : f u (v+d)=c := by simpa using mono (0,1)
  have a₁ : f (u+d) (v+d)=c := by simpa using mono (1,1)
  have a₂ : f (u+d) v=c := by simpa using mono (1,0)
  have a₃ : f u (v+d+d)=c := by simpa [Nat.mul_two,add_assoc] using mono (0,2)
  have a₄ : f (u+d) (v+d+d)=c := by simpa [Nat.mul_two,add_assoc] using mono (1,2)
  exact ⟨u,v,d,hd,by omega,by omega,a₀.trans a₁.symm,a₀.trans a₂.symm,a₀.trans a₃.symm,a₀.trans a₄.symm⟩

variable {T : ℕ → ℕ → ℕ}

/-- Uniformly bounded displacement for the two high blocks, even after
translating the second coordinate by an arbitrary N. -/
theorem shifted (h : Good T) (k r : ℕ) :
    ∃ R : ℕ, ∀ N : ℕ, ∃ x z : ℕ, x≤R ∧ z≤R ∧ 0<z ∧ ∀ i j : ℕ, i≤r → j≤r →
      k ≤ T (x+i) (N+x+z+j) ∧ k ≤ T (x+i) (N+z+j) := by
  let κ := Fin (r+1) → Fin (r+1) → Fin (k+1) × Fin (k+1)
  obtain ⟨R,H⟩ := boundedCorners κ
  refine ⟨R,?_⟩
  intro N
  let f : ℕ → ℕ → κ := fun x z i j =>
    (cap k (T (x+i.val) (N+x+z+j.val)),cap k (T (x+i.val) (N+z+j.val)))
  obtain ⟨u,v,d,hd,hu,hv,l₁,l₂,l₃,l₄⟩ := H f
  refine ⟨u,v+d,hu,hv,by omega,?_⟩
  intro i j hi hj
  let I : Fin (r+1) := ⟨i,by omega⟩
  let J : Fin (r+1) := ⟨j,by omega⟩
  have eq (p q : ℕ) (l : f u (v+d) = f p q) := congrFun (congrFun l I) J
  obtain ⟨a₁,b₁⟩ := Prod.mk.inj (eq _ _ l₁)
  obtain ⟨a₂,_⟩ := Prod.mk.inj (eq _ _ l₂)
  obtain ⟨a₃,b₃⟩ := Prod.mk.inj (eq _ _ l₃)
  have b₄ := (Prod.mk.inj (eq _ _ l₄)).2
  have r₁ : u+d+i=u+i+d := by omega
  have r₂ : N+(u+d)+v+j=N+u+(v+d)+j := by omega
  have r₃ : N+u+(v+d+d)+j=N+u+(v+d)+j+d := by omega
  have r₄ : N+(u+d)+(v+d)+j=N+u+(v+d)+j+d := by omega
  have r₅ : N+(v+d+d)+j=N+(v+d)+j+d := by omega
  simp only [I,J,r₁,r₂,r₃,r₄,r₅] at a₁ a₂ a₃ b₁ b₃ b₄
  exact ⟨high h hd a₁ a₂ a₃,high h hd b₄ b₁ b₃⟩

theorem strip (h : Good T) (k M : ℕ) :
    ∃ R : ℕ, ∀ N : ℕ, ∃ y : ℕ, N≤y ∧ y≤N+R ∧
      ∀ j≤M, ∀ c<k, ∃ p : ℕ, M<p ∧ p≤R ∧ T p (y+j) = c := by
  obtain ⟨B,hB⟩ := shifted h k (2*M)
  refine ⟨B+B+M,?_⟩
  intro N
  obtain ⟨x,z,hx,hz,_,g⟩ := hB N
  refine ⟨N+x+z+M,by omega,by omega,?_⟩
  intro j hj c hc
  have hh : k ≤ T (x+M) (N+x+z+M+j) := by
    rw [add_assoc _ M j]
    exact (g _ _ (by omega) (by omega)).1
  obtain ⟨d,_,hd,_,e,f,_⟩ := lower h (lt_of_lt_of_le hc hh)
  refine ⟨x+M-d,?_,by omega,e⟩
  by_contra! hl
  have hb := (g M (x+M-d+j) (by omega) (by omega)).2
  rw [show N+z+(x+M-d+j)=N+x+z+M+j-d by omega] at hb
  omega
#print axioms strip
end Escape
