import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
namespace OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs

/-- `(A 0, A 1, A 2)` is a feasible allocation: pairwise disjoint independent sets of `G`. -/
def IsFeasible {m : ℕ} (G : SimpleGraph (Fin m)) (A : Fin 3 → Finset (Fin m)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ∀ i, ∀ u ∈ A i, ∀ w ∈ A i, ¬ G.Adj u w

/-- No unallocated good can be added to any bundle keeping it independent. -/
def IsMaximal {m : ℕ} (G : SimpleGraph (Fin m)) (A : Fin 3 → Finset (Fin m)) : Prop :=
  ∀ u : Fin m, (∀ i, u ∉ A i) → ∀ i, ∃ w ∈ A i, G.Adj u w

/-- Envy-freeness up to one good. -/
def IsEF1 {m : ℕ} (v : Fin 3 → Fin m → ℝ) (A : Fin 3 → Finset (Fin m)) : Prop :=
  ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, v i h ≤ ∑ h ∈ A i, v i h

variable {m : ℕ} {G : SimpleGraph (Fin m)} {A : Fin 3 → Finset (Fin m)}
variable {v : Fin 3 → Fin m → ℝ}

theorem extend (f : IsFeasible G A) :
    ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ ∀ i, A i ⊆ B i := by
  classical
  let S := Finset.univ.filter fun B : Fin 3 → Finset (Fin m) =>
    IsFeasible G B ∧ ∀ i, A i ⊆ B i
  have ha : A ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, fun _ => Finset.Subset.refl _⟩
  obtain ⟨B, hb, opt⟩ := Finset.exists_max_image S (fun B => ∑ i, (B i).card) ⟨_, ha⟩
  obtain ⟨g, sub⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨B, g, ?_, sub⟩
  intro x hx k
  by_contra bad
  let C := fun i => if i = k then insert x (B i) else B i
  have bc (i) : B i ⊆ C i := by
    unfold C
    split <;> simp
  have mem (i y) (h : y ∈ C i) : y ∈ B i ∨ y = x ∧ i = k := by
    unfold C at h
    split at h
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact .inr ⟨rfl, by assumption⟩
      · exact .inl h
    · exact .inl h
  have add : IsFeasible G C := by
    constructor
    · intro i j h
      refine Finset.disjoint_left.mpr ?_
      intro y hi hj
      rcases mem i y hi with b | ⟨rfl, rfl⟩ <;> rcases mem j _ hj with c | ⟨e₁, e₂⟩ <;> subst_vars
      · exact Finset.disjoint_left.mp (g.1 i j h) b c
      · exact hx i b
      · exact hx j c
      · exact h rfl
    · intro i y hy z hz e
      rcases mem i y hy with b | ⟨rfl, rfl⟩ <;> rcases mem _ z hz with c | ⟨e₁, e₂⟩ <;> subst_vars
      · exact g.2 i y b z c e
      · exact bad ⟨y,b,e.symm⟩
      · exact bad ⟨z,c,e⟩
      · exact e.ne rfl
  have hc : C ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,add,fun i => (sub i).trans (bc i)⟩
  apply (not_lt_of_ge (opt C hc))
  apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (bc i))
  exact ⟨k, Finset.mem_univ _, by simp [C, Finset.card_insert_of_notMem (hx k)]⟩

lemma picks (hm : 3 ≤ m) (v : Fin 3 → Fin m → ℝ) :
    ∃ p : Fin 3 → Fin m, Function.Injective p ∧
      ∀ x, (∀ i, x ≠ p i) → ∀ i, v i x ≤ v i (p i) := by
  classical
  let S := Finset.univ.filter fun p : Fin 3 → Fin m => Function.Injective p
  have h : Fin.castLE hm ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.castLE_injective hm⟩
  obtain ⟨p,hp,opt⟩ := Finset.exists_max_image S (fun p => ∑ i, v i (p i)) ⟨_,h⟩
  have inj := (Finset.mem_filter.mp hp).2
  refine ⟨p,inj,?_⟩
  intro x fresh k
  let q := fun i => if i = k then x else p i
  have hq : q ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i j e
    unfold q at e
    split at e <;> split at e
    · omega
    · exact False.elim (fresh _ e)
    · exact False.elim (fresh _ e.symm)
    · exact inj e
  by_contra! bad
  apply not_lt_of_ge (opt q hq)
  refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ _, by simpa [q]⟩
  intro i _
  by_cases e : i = k
  · subst i
    simpa [q] using bad.le
  simp [q,e]

/-- A sufficient condition on the goods left after the first three picks. -/
theorem withPicks (nonneg : ∀ i x, 0 ≤ v i x) (p : Fin 3 → Fin m)
    (inj : Function.Injective p)
    (bound : ∀ i j (T : Finset (Fin m)), (∀ x ∈ T, ∀ k, x ≠ p k) →
      (∀ x ∈ T, ¬ G.Adj (p j) x) → (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      ∑ x ∈ T, v i x ≤ v i (p i)) :
    ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 v B := by
  have f : IsFeasible G (fun i => {p i}) := by
    constructor
    · intro i j diff
      simpa using inj.ne diff
    · intro i x hx y hy
      simp only [Finset.mem_singleton] at hx hy
      rw [hx,hy]
      exact G.loopless.irrefl _
  obtain ⟨B,g,h,sub⟩ := extend f
  have mark (i) : p i ∈ B i := sub i (by simp)
  refine ⟨B,g,h,?_⟩
  intro i j
  refine Or.inr ⟨p j,mark j,?_⟩
  have le : v i (p i) ≤ ∑ x ∈ B i, v i x := by
    apply Finset.single_le_sum (fun x _ => nonneg i x) (mark i)
  refine le_trans (bound i j _ ?_ ?_ ?_) le
  · intro x hx k e
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    by_cases eq : j = k
    · exact ne (eq ▸ e)
    · subst x
      exact Finset.disjoint_left.mp (g.1 j k eq) mem (mark k)
  · intro x hx
    exact g.2 j _ (mark j) _ (Finset.mem_erase.mp hx).2
  · intro x hx y hy
    exact g.2 j _ (Finset.mem_erase.mp hx).2 _ (Finset.mem_erase.mp hy).2

theorem smallIndependent (hm : 3 ≤ m) (nonneg : ∀ i x, 0 ≤ v i x)
    (small : ∀ S : Finset (Fin m), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ 2) :
    ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 v B := by
  obtain ⟨p,inj,rank⟩ := picks hm v
  apply withPicks nonneg p inj
  intro i j T fresh adj ind
  have size := small (insert (p j) T) (by
    intro x hx y hy e
    rcases Finset.mem_insert.mp hx with rfl | h <;>
      rcases Finset.mem_insert.mp hy with rfl | h'
    · exact e.ne rfl
    · exact adj y h' e
    · exact adj x h e.symm
    · exact ind x h y h' e)
  rw [Finset.card_insert_of_notMem (show p j ∉ T from fun h => fresh _ h j rfl)] at size
  by_cases emp : T = ∅
  · simpa [emp] using nonneg i (p i)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 from by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
    omega)
  simpa using rank x (fresh x (by simp)) i

theorem allSmallIndependent (nonneg : ∀ i x, 0 ≤ v i x)
    (small : ∀ S : Finset (Fin m), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ 2) :
    ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 v B := by
  by_cases hm : 3 ≤ m
  · exact smallIndependent hm nonneg small
  let B (i : Fin 3) := Finset.univ.filter fun a : Fin m => a.val = i.val
  have mem (i x) : x ∈ B i ↔ x.val = i.val := by simp [B]
  refine ⟨B, ⟨?_,?_⟩,?_,?_⟩
  · intro i j h
    exact Finset.disjoint_left.mpr fun {x} hi hj =>
      h (Fin.ext (((mem _ _).mp hi).symm.trans ((mem _ _).mp hj)))
  · intro i x hx y hy e
    exact e.ne (Fin.ext (((mem _ _).mp hx).trans ((mem _ _).mp hy).symm))
  · intro x hx
    exact False.elim (hx ⟨x.val, by omega⟩ ((mem _ _).mpr rfl))
  · intro i j
    by_cases h : B j = ∅
    · exact Or.inl h
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have eq : B j = {x} := by
      ext y
      rw [mem, ← (mem _ _).mp hx, Finset.mem_singleton, Fin.ext_iff]
    refine Or.inr ⟨x,hx,?_⟩
    rw [eq, Finset.erase_singleton, Finset.sum_empty]
    exact Finset.sum_nonneg (fun y _ => nonneg i y)

#print axioms withPicks
#print axioms allSmallIndependent
end OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
