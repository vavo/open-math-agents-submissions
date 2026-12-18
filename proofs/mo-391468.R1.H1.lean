import OMAReductions.R_mo_391468_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_391468_R1.H1 := by
  classical
  intro X K A cover trans bound
  let S : Setoid X := {
    r := fun x y => ∃ B ∈ A, x ∈ B ∧ y ∈ B
    iseqv := {
      refl := by
        intro x
        obtain ⟨B,hB,hx⟩ := Set.mem_sUnion.mp (show x ∈ ⋃₀ A by rw [cover]; trivial)
        exact ⟨B,hB,hx,hx⟩
      symm := fun ⟨B,hB,hx,hy⟩ => ⟨B,hB,hy,hx⟩
      trans := fun h g => trans h g
    }
  }
  let π : X → Quotient S := Quotient.mk S
  let F (i : Quotient S) : Set X := {x | π x = i}
  have emb (i : Quotient S) : Nonempty (F i ↪ K) := by
    apply (Cardinal.le_def (F i) K).mp
    apply le_of_lt
    apply bound
    intro x hx y hy _
    exact @Quotient.exact X S x y ((show π x = i from hx).trans (show π y = i from hy).symm)
  let c (i : Quotient S) := Classical.choice (emb i)
  have same (i j : Quotient S) (x : F i) (y : F j) (h : i = j)
      (e : c i x = c j y) : x.val = y.val := by
    subst j
    exact congrArg Subtype.val ((c i).injective e)
  refine ⟨fun x => c (π x) ⟨x,rfl⟩, ?_⟩
  intro B hB x hx y hy e
  exact same (π x) (π y) ⟨x,rfl⟩ ⟨y,rfl⟩
    (@Quotient.sound X S x y ⟨B,hB,hx,hy⟩) e
