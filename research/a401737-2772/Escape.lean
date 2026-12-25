import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic.Ring
namespace Escape
open Combinatorics
def Good (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y : ℕ, IsLeast {c : ℕ | ¬∃ d : ℕ, 1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧
    T (x - d) y = c ∧ T x (y - d) = c ∧ T (x - d) (y - d) = c} (T x y)

variable {T : ℕ → ℕ → ℕ}

lemma noSquare (h : Good T) {x y d : ℕ} (hd : 0<d)
    (h₁ : T x y = T (x+d) (y+d)) (h₂ : T (x+d) y = T (x+d) (y+d))
    (h₃ : T x (y+d) = T (x+d) (y+d)) : False := by
  apply (h (x+d) (y+d)).1
  exact ⟨d,hd,by omega,by omega,by simpa,by simpa,by simpa⟩

def cap (k v : ℕ) : Fin (k+1) := ⟨min v k,by omega⟩

lemma high (h : Good T) {x y d k : ℕ} (hd : 0<d)
    (h₁ : cap k (T x y) = cap k (T (x+d) (y+d)))
    (h₂ : cap k (T x y) = cap k (T (x+d) y))
    (h₃ : cap k (T x y) = cap k (T x (y+d))) : k ≤ T x y := by
  have l₁ := congrArg Fin.val h₁
  have l₂ := congrArg Fin.val h₂
  have l₃ := congrArg Fin.val h₃
  simp only [cap] at l₁ l₂ l₃
  by_contra! he
  exact noSquare (x:=x) (y:=y) h hd (by omega) (by omega) (by omega)

lemma corners (κ : Type) [Finite κ] (f : ℕ → ℕ → κ) :
    ∃ u v d : ℕ, 0<d ∧ f u (v+d) = f (u+d) (v+d) ∧
      f u (v+d) = f (u+d) v ∧ f u (v+d) = f u (v+d+d) ∧
      f u (v+d) = f (u+d) (v+d+d) := by
  let S : Finset (ℕ × ℕ) := {(0,1),(1,1),(1,0),(0,2),(1,2)}
  obtain ⟨d,hd,⟨u,v⟩,c,hc⟩ := exists_mono_homothetic_copy S (fun p => f p.1 p.2)
  have l₀ := hc (0,1) (by simp [S])
  have l₁ := hc (1,1) (by simp [S])
  have l₂ := hc (1,0) (by simp [S])
  have l₃ := hc (0,2) (by simp [S])
  have l₄ := hc (1,2) (by simp [S])
  simp [nsmul_eq_mul, Nat.mul_two, add_comm d u, add_comm d v,
    show d+d+v=v+d+d by omega] at l₀ l₁ l₂ l₃ l₄
  exact ⟨u,v,d,hd,l₀.trans l₁.symm,l₀.trans l₂.symm,l₀.trans l₃.symm,l₀.trans l₄.symm⟩

/-- Two high blocks separated by exactly their shared first coordinate. -/
theorem blocks (h : Good T) (a b k r : ℕ) (hb : 0<b) :
    ∃ u v : ℕ, 0<v ∧ ∀ i j : ℕ, i≤r → j≤r →
      k ≤ T (a+b*u+i) (a+b*u+b*v+j) ∧ k ≤ T (a+b*u+i) (b*v+j) := by
  let f : ℕ → ℕ → Fin (r+1) → Fin (r+1) → Fin (k+1) × Fin (k+1) :=
    fun u v i j => (cap k (T (a+b*u+i.val) (a+b*u+b*v+j.val)),
      cap k (T (a+b*u+i.val) (b*v+j.val)))
  obtain ⟨u,v,d,hd,l₁,l₂,l₃,l₄⟩ := corners _ f
  refine ⟨u,v+d,by omega,?_⟩
  intro i j hi hj
  let I : Fin (r+1) := ⟨i,by omega⟩
  let J : Fin (r+1) := ⟨j,by omega⟩
  have eq (p q : ℕ) (l : f u (v+d) = f p q) :=
    congrFun (congrFun l I) J
  obtain ⟨a₁,b₁⟩ := Prod.mk.inj (eq _ _ l₁)
  obtain ⟨a₂,_⟩ := Prod.mk.inj (eq _ _ l₂)
  obtain ⟨a₃,b₃⟩ := Prod.mk.inj (eq _ _ l₃)
  have b₄ := (Prod.mk.inj (eq _ _ l₄)).2
  have p := Nat.mul_pos hb hd
  have r₁ : a+b*(u+d)+i=a+b*u+i+b*d := by ring
  have r₂ : a+b*(u+d)+b*v+j=a+b*u+b*(v+d)+j := by ring
  have r₃ : a+b*u+b*(v+d+d)+j=a+b*u+b*(v+d)+j+b*d := by ring
  have r₄ : a+b*(u+d)+b*(v+d)+j=a+b*u+b*(v+d)+j+b*d := by ring
  have r₅ : b*(v+d+d)+j=b*(v+d)+j+b*d := by ring
  simp only [I,J,r₁,r₂,r₃,r₄,r₅] at a₁ a₂ a₃ b₁ b₃ b₄
  exact ⟨high h p a₁ a₂ a₃,high h p b₄ b₁ b₃⟩

#print axioms blocks
end Escape
