import Packing2

namespace Cross
open Finset
variable {α : Type} [DecidableEq α] {P Q : Finset (Finset α)} {k i j : ℕ}

def Reaches (P : Finset (Finset α)) (i : ℕ) (A : Finset α) : Prop :=
  ∃ a : Fin i → Finset α, StrictMono a ∧ ∀ t, a t ∈ P ∧ a t ⊆ A

def NoLong (P : Finset (Finset α)) (l : ℕ) : Prop :=
  ¬ ∃ a : Fin l → Finset α, StrictMono a ∧ ∀ t, a t ∈ P

def dual [Fintype α] (Q : Finset (Finset α)) : Finset (Finset α) :=
  Q.image (fun x => xᶜ)

theorem conflict [Fintype α] {A B : Finset α}
    (hp : Reaches P i A) (hq : Reaches Q j B)
    (h : NoLong (P ∪ dual Q) (i+j))
    (hole : ∃ x, x ∉ A ∧ x ∉ B) :
    (A ∩ B).Nonempty := by
  obtain ⟨a,ha,pa⟩ := hp
  obtain ⟨b,hb,pb⟩ := hq
  obtain ⟨x,xA,xB⟩ := hole
  by_contra empty
  let c : Fin j → Finset α := fun u => (b u.rev)ᶜ
  have hc : StrictMono c := by
    intro u v huv
    exact compl_lt_compl_iff_lt.mpr (hb (Fin.rev_lt_rev.mpr huv))
  have cross : ∀ u v, a u < c v := by
    intro u v
    apply lt_of_le_not_ge
    · change a u ⊆ (b v.rev)ᶜ
      intro y hy
      exact mem_compl.mpr fun h' => empty ⟨y,mem_inter.mpr ⟨(pa u).2 hy,(pb v.rev).2 h'⟩⟩
    · intro bad
      exact xA ((pa u).2 (bad (show x ∈ c v from mem_compl.mpr fun h' => xB ((pb v.rev).2 h'))))
  apply h
  refine ⟨Fin.append a c, ?_, ?_⟩
  · intro u v
    induction u using Fin.addCases <;> induction v using Fin.addCases <;>
      simp [ha.lt_iff_lt,hc.lt_iff_lt,cross, Fin.lt_def,-Fin.val_fin_lt]
    omega
  · intro u
    induction u using Fin.addCases with
    | left t => rw [Fin.append_left]; exact mem_union_left _ (pa t).1
    | right t =>
      rw [Fin.append_right]
      exact mem_union_right _ (mem_image.mpr ⟨_, (pb t.rev).1, rfl⟩)

theorem many_losses [Fintype α] {A : Finset α} {T : Finset (Finset α)}
    (high : Reaches P i A) (noLong : NoLong (P ∪ dual Q) (i+j))
    (hole : ∃ x, x ∉ A ∧ ∀ B ∈ T, x ∉ B)
    (low : ∀ B ∈ T, Reaches Q j B)
    (robust : Robust T r)
    (cap : ∀ B ∈ T, (B ∩ A).card ≤ e)
    (m : ℕ) (hm : ∀ u < m, u * e < r) :
    ∃ U ⊆ T, U.card = m ∧
      Set.Pairwise (U : Set (Finset α)) (fun B C => Disjoint (B ∩ A) (C ∩ A)) ∧
      ∀ B ∈ U, ¬ Reaches P i (A \ (B ∩ A)) := by
  obtain ⟨x,hx,hxx⟩ := hole
  have nonempty : ∀ B ∈ T, (B ∩ A).Nonempty := by
    intro B hB
    rw [inter_comm]
    exact conflict high (low B hB) noLong ⟨x,hx,hxx B hB⟩
  obtain ⟨U,sub,card,sep⟩ := pack robust A nonempty cap m hm
  refine ⟨U,sub,card,sep,?_⟩
  intro B hB reaches
  have hx' : x ∉ A \ (B ∩ A) := fun hx' => hx (mem_sdiff.mp hx').1
  obtain ⟨y,hy⟩ := conflict reaches (low B (sub hB)) noLong ⟨x,hx',hxx B (sub hB)⟩
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  exact (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨hb,(mem_sdiff.mp ha).1⟩)

#print axioms conflict
#print axioms many_losses
end Cross
