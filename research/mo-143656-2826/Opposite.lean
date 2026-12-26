import Counting
namespace Ports

variable {α : Type}

def split (a b c d : α) :=
  (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∨
  (b ≠ d ∧ b ≠ a ∧ c ≠ d ∧ c ≠ a)

theorem partitions (a b c d : α) :
    split a b c d ↔ a ≠ c ∧ b ≠ d := by
  unfold split
  constructor
  · rintro (⟨p,_,_,q⟩|⟨q,_,_,p⟩)
    · exact ⟨p,q⟩
    · exact ⟨Ne.symm p,q⟩
  rintro ⟨ac,bd⟩
  by_cases h : a = d
  · subst d
    exact Or.inr ⟨bd,bd,Ne.symm ac,Ne.symm ac⟩
  by_cases k : b = c
  · subst c
    exact Or.inr ⟨bd,Ne.symm ac,bd,Ne.symm ac⟩
  exact Or.inl ⟨ac,h,k,bd⟩

theorem rigid (a b c d : Fin 3 → α) :
    (¬ ∃ i j k l, split (a i) (b j) (c k) (d l)) ↔
    (∃ x, (∀ i, a i = x) ∧ ∀ k, c k = x) ∨
    (∃ x, (∀ j, b j = x) ∧ ∀ l, d l = x) := by
  constructor
  · intro h
    by_cases ac : ∀ i k, a i = c k
    · exact Or.inl ⟨c 0, fun i => ac i 0, fun k => (ac 0 k).symm.trans (ac 0 0)⟩
    push Not at ac
    obtain ⟨i,k,ne⟩ := ac
    have bd (j l) : b j = d l := by
      by_contra h'
      exact h ⟨i,j,k,l,(partitions _ _ _ _).mpr ⟨ne,h'⟩⟩
    exact Or.inr ⟨d 0, fun j => bd j 0, fun l => (bd 0 l).symm.trans (bd 0 0)⟩
  · rintro h ⟨i,j,k,l,t⟩
    obtain ⟨p,q⟩ := (partitions _ _ _ _).mp t
    rcases h with ⟨x,u,v⟩|⟨x,u,v⟩
    · exact p ((u i).trans (v k).symm)
    · exact q ((u j).trans (v l).symm)
#print axioms rigid
end Ports
