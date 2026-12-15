import OMAReductions.R_opg_seymours_second_neighbourhood_conjecture_R1

-- Step opg-seymours-second-neighbourhood-conjecture.R1.H1: hypothesis H1 of reduction opg-seymours-second-neighbourhood-conjecture.R1
-- Credit: @vavo

open OMA.S_opg_seymours_second_neighbourhood_conjecture

namespace TournamentOrder

variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

private def cost : List V → ℕ
  | [] => 0
  | x :: l => (l.filter (fun y => decide (G.Adj x y))).length + cost l

private def two (v x : V) : Prop :=
  x ≠ v ∧ ¬ G.Adj v x ∧ ∃ u, G.Adj v u ∧ G.Adj u x

private instance (v x : V) : Decidable (two G v x) := by unfold two; infer_instance

private def gap (v : V) (l : List V) : ℤ :=
  ((l.filter (fun y => decide (G.Adj v y))).length : ℤ) -
    (l.filter (fun y => decide (two G v y))).length

omit [Fintype V] [DecidableEq V] in
private lemma consCost (x : V) {p q : List V} (h : p.Perm q) (c : cost G q ≤ cost G p) :
    cost G (x :: q) ≤ cost G (x :: p) := by
  simp only [cost, (h.filter (fun y => decide (G.Adj x y))).length_eq]
  omega

-- Moving x to the right across p saves at least the surplus of first neighbours.
private lemma slide (v x : V) (p q : List V)
    (dom : ∀ y ∈ p, G.Adj v y → G.Adj x y ∧ ¬ G.Adj y x)
    (cover : ∀ y ∈ p, G.Adj v y ∨ two G v y) :
    (cost G (p ++ x :: q) : ℤ) + gap G v p ≤ cost G (x :: (p ++ q)) := by
  induction p with
  | nil => simp [gap]
  | cons a p ih =>
    have h := ih (fun y hy => dom y (by simp [hy])) (fun y hy => cover y (by simp [hy]))
    simp only [List.cons_append, cost, List.filter_append, List.length_append,
      gap, List.filter_cons] at h ⊢
    rcases cover a (by simp) with ha | ha
    · obtain ⟨h₁,h₂⟩ := dom a (by simp) ha
      have hn : ¬ two G v a := fun t => t.2.1 ha
      simp [ha,h₁,h₂,hn] at h ⊢
      omega
    · have hn := ha.2.1
      by_cases h₁ : G.Adj x a <;> by_cases h₂ : G.Adj a x <;>
        simp [ha,hn,h₁,h₂] at h ⊢ <;> omega

private lemma expose (ori : IsOriented G)
    (tour : ∀ u w, u ≠ w → G.Adj u w ∨ G.Adj w u) (v : V) (l : List V) :
    ∃ p q, l.Perm (p ++ q) ∧ cost G (p ++ q) ≤ cost G l ∧
      (∀ y ∈ p, G.Adj v y ∨ two G v y) ∧ 0 ≤ gap G v p ∧ gap G v l ≤ gap G v p := by
  induction l with
  | nil => exact ⟨[],[],List.Perm.refl _,le_rfl,by simp,by simp [gap],le_rfl⟩
  | cons x l ih =>
    obtain ⟨p,q,perm,cost_le,cover,pos,bound⟩ := ih
    have hc := consCost G x perm cost_le
    by_cases hx : G.Adj v x ∨ two G v x
    · by_cases hg : 0 ≤ gap G v (x :: l)
      · have le : gap G v (x :: l) ≤ gap G v (x :: p) := by
          simp only [gap, List.filter_cons] at bound ⊢
          split_ifs <;> simp_all only [List.length_cons, Nat.cast_add, Nat.cast_one] <;> omega
        refine ⟨x :: p,q,perm.cons x,hc,?_,hg.trans le,le⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx
        · exact cover _ h
      · exact ⟨[],x :: l,List.Perm.refl _,le_rfl,by simp,by simp [gap],
          (le_of_not_ge hg).trans (by simp [gap])⟩
    · push Not at hx
      have dom (y : V) (hy : y ∈ p) (ha : G.Adj v y) : G.Adj x y ∧ ¬ G.Adj y x := by
        have ne : x ≠ y := fun h => hx.1 (h.symm ▸ ha)
        have hn : ¬ G.Adj y x := by
          intro h
          exact hx.2 ⟨fun he => ori v y ha (he ▸ h),hx.1,y,ha,h⟩
        exact ⟨(tour x y ne).resolve_right hn,hn⟩
      have slide_le := slide G v x p q dom cover
      refine ⟨p,x :: q,(perm.cons x).trans List.perm_middle.symm,by omega,cover,pos,?_⟩
      simp [gap,hx.1,hx.2] at bound ⊢; exact bound

private lemma best (ori : IsOriented G)
    (tour : ∀ u w, u ≠ w → G.Adj u w ∨ G.Adj w u) [Nonempty V] :
    ∃ v, outdegree G v ≤ secondOutdegree G v := by
  classical
  let all := (Finset.univ : Finset V).toList
  have ex : ∃ n : ℕ, ∃ l, all.Perm l ∧ cost G l = n :=
    ⟨_,all,List.Perm.refl _,rfl⟩
  obtain ⟨l,perm,eq⟩ := Nat.find_spec ex
  have nd := perm.nodup_iff.mp (Finset.nodup_toList _)
  have full : l.toFinset = Finset.univ := by
    ext x
    simp [← perm.mem_iff, all]
  cases l with
  | nil =>
    obtain ⟨x⟩ := ‹Nonempty V›
    have : x ∈ ([] : List V).toFinset := full.symm ▸ Finset.mem_univ x
    simp at this
  | cons v l =>
    obtain ⟨p,q,hp,hc,cover,_,bound⟩ := expose G ori tour v l
    have hs := slide G v v p q (fun y _ ha => ⟨ha,ori _ _ ha⟩) cover
    have hcost := consCost G v hp hc
    have least : Nat.find ex ≤ cost G (p ++ v :: q) :=
      Nat.find_min' ex ⟨_,perm.trans ((hp.cons v).trans List.perm_middle.symm),rfl⟩
    have nonpos : gap G v l ≤ 0 := by omega
    have no : ¬ G.Adj v v := fun h => ori _ _ h h
    have nonpos' : gap G v (v :: l) ≤ 0 := by
      simpa [gap, no, two] using nonpos
    unfold gap at nonpos'
    rw [← List.toFinset_card_of_nodup (nd.filter _),
        ← List.toFinset_card_of_nodup (nd.filter _),
        List.toFinset_filter, List.toFinset_filter, full] at nonpos'
    refine ⟨v, ?_⟩
    have eq2 : (Finset.univ.filter (fun x => decide (two G v x) = true)).card =
        secondOutdegree G v := by
      unfold secondOutdegree
      congr 1
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => ⟨of_decide_eq_true, fun h => decide_eq_true (show two G v x from h)⟩
    rw [eq2] at nonpos'
    simpa [outdegree, sub_nonpos] using nonpos'

end TournamentOrder

theorem OMA.solution : OMA.R_opg_seymours_second_neighbourhood_conjecture_R1.H1 := by
  intro V _ _ _ G _ ori tour _ _
  exact TournamentOrder.best G ori tour
