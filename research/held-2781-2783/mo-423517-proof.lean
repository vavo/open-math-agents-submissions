import OMAStatements.S_mo_423517

-- Credit: @vavo
open OMA.S_mo_423517

theorem OMA.solution : type_of% @OMA.S_mo_423517.main := by
  intro Γ P ht
  have mem (ξ κ : Ordinal.{0}) :
      κ ∈ M Γ P ξ ↔ κ ∈ P ∧ ∀ β < ξ, Indescribable Γ (M Γ P β) κ := by
    rw [M]
    rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext κ
    simp [mem 0]
  · intro β ξ h κ hk
    obtain ⟨hp,hr⟩ := (mem ξ κ).mp hk
    exact (mem β κ).mpr ⟨hp, fun γ hg => hr γ (hg.trans_le h)⟩
  · intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro κ hk
      by_contra! he
      obtain ⟨π,hπ,lt,_⟩ := ((mem ξ κ).mp hk).2 κ he _ ht ∅ trivial
      exact (not_lt_of_ge (ih κ he π hπ)) lt
  · constructor
    · intro β ξ hb κ hk φ hf A hA
      let S := {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)}
      obtain ⟨π,hπ,hlt,hφ⟩ := ((mem ξ κ).mp hk).2 β hb φ hf A hA
      have ne : S.Nonempty := ⟨π,hπ,hφ⟩
      obtain ⟨ρ,hρ⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → _ → Prop)).has_min S ne
      have least : IsLeast S ρ := ⟨hρ.1,fun _ hm => le_of_not_gt (hρ.2 _ hm)⟩
      refine ⟨ρ,least,lt_of_le_of_lt (least.2 (show π ∈ S from ⟨hπ,hφ⟩)) hlt,?_⟩
      intro he
      obtain ⟨τ,hm,lt,ha⟩ := ((mem _ ρ).mp he).2 β (Order.lt_succ β) φ hf A hρ.1.2
      exact hρ.2 τ ⟨hm,ha⟩ lt
    · intro Δ exp κ hp hΔ
      have levels (ξ : Ordinal.{0}) (le : ξ ≤ κ) : κ ∈ M Γ P ξ := by
        induction ξ using WellFoundedLT.induction with
        | ind ξ ih =>
          refine (mem ξ κ).mpr ⟨hp,?_⟩
          intro β hb φ hf A ha
          obtain ⟨ψ,hψ,B,hB⟩ := exp φ hf A β
          have bl := hb.trans_le le
          obtain ⟨π,hm,lt,h⟩ := hΔ ψ hψ B ((hB κ hp).mpr ⟨bl,ha,ih β hb bl.le⟩)
          exact ⟨π,((hB π hm).mp h).2.2,lt,((hB π hm).mp h).2.1⟩
      refine ⟨levels,?_⟩
      intro β hb
      have ne : (M Γ P β).Nonempty := ⟨κ,levels β hb.le⟩
      obtain ⟨π,hπ⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → _ → Prop)).has_min _ ne
      obtain ⟨τ,hm,lt,_⟩ := ((mem κ κ).mp (levels κ le_rfl)).2 β hb _ ht ∅ trivial
      refine ⟨π,lt_of_le_of_lt (le_of_not_gt (hπ.2 τ hm)) lt,hπ.1,?_⟩
      intro he
      obtain ⟨σ,hs,lt',_⟩ := ((mem _ π).mp he).2 β (Order.lt_succ β) _ ht ∅ trivial
      exact hπ.2 σ hs lt'
