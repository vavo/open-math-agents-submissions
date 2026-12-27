import Packing2
namespace Cross
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def Descends (h : Finset α → ℕ) : Prop :=
  ∀ A, 0 < h A → ∃ x ∈ A, h A ≤ h (A.erase x) + 1

def Ascends (h : Finset α → ℕ) (K : ℕ) : Prop :=
  ∀ A, h A < K → ∃ x ∉ A, h (insert x A) ≤ h A + 1

variable {h : Finset α → ℕ} {p : Finset β → ℕ} {K : ℕ}

theorem attach_down (hd : Descends h) (pd : Descends p) (A : Finset α) (B : Finset β)
    (pos : 0 < max (h A) (p B)) :
    (∃ x ∈ A, max (h A) (p B) ≤ max (h (A.erase x)) (p B) + 1) ∨
    (∃ y ∈ B, max (h A) (p B) ≤ max (h A) (p (B.erase y)) + 1) := by
  by_cases a : h A = 0
  · obtain ⟨y,hy,step⟩ := pd B (by omega)
    exact .inr ⟨y,hy,by omega⟩
  · obtain ⟨x,hx,step⟩ := hd A (by omega)
    exact .inl ⟨x,hx,by omega⟩

omit [DecidableEq β] in
theorem attach_up (hu : Ascends h K) (A : Finset α) (B : Finset β)
    (lt : max (h A) (p B) < K) :
    ∃ x ∉ A, max (h (insert x A)) (p B) ≤ max (h A) (p B) + 1 := by
  obtain ⟨x,hx,step⟩ := hu A (by omega)
  exact ⟨x,hx,by omega⟩

#print axioms attach_down
#print axioms attach_up
end Cross
