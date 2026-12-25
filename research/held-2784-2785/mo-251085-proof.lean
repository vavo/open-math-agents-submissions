import OMAStatements.S_mo_251085

-- Credit: @vavo

open OMA.S_mo_251085 Finset

private lemma closed_stellar {V : Type} [DecidableEq V] {K : Set (Finset V)}
    (h : IsComplex K) (σ : Finset V) (v : V) :
    IsComplex (stellar K σ v) := by
  intro s hs t ht
  rcases hs with ⟨a,b⟩ | ⟨_,a,b,c⟩
  · exact Or.inl ⟨h s a t ht, fun e => b (e.trans ht)⟩
  have sub := erase_subset_erase v ht
  by_cases hv : v ∈ t
  · exact Or.inr ⟨hv, h _ a _ sub, fun e => b (e.trans sub),
      h _ c _ (union_subset_union sub (Subset.refl _))⟩
  · rw [erase_eq_of_notMem hv] at sub
    exact Or.inl ⟨h _ a _ sub, fun e => b (e.trans sub)⟩

theorem OMA.solution : type_of% @OMA.S_mo_251085.main := by
  intro V _ N K K' σ τ v hN hK hNK hNK' flip hv hvt
  obtain ⟨hσ, dis, hs, ht, link, defK⟩ := flip
  have avoid (s) (h : s ∈ K) : ¬ τ ⊆ s := fun e => ht (hK s h τ e)
  have hτ : τ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    exact fun e => avoid σ hs (by rw [e]; exact empty_subset _)
  have joinK (s : Finset V) :
      s ∪ σ ∈ K ↔ s ⊆ σ ∪ τ ∧ ¬ τ ⊆ s := by
    have d : Disjoint (s \ σ) σ :=
      Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    constructor
    · intro h
      have a := ((link _).mp ⟨d, by rw [sdiff_union_self_eq_union]; exact h⟩).1
      refine ⟨?_, avoid s (hK _ h _ subset_union_left)⟩
      intro x hx
      by_cases e : x ∈ σ
      · exact mem_union.mpr (Or.inl e)
      · exact mem_union.mpr (Or.inr (a (mem_sdiff.mpr ⟨hx,e⟩)))
    · rintro ⟨a,b⟩
      have e : s \ σ ⊂ τ := by
        refine ⟨?_,fun z => b (z.trans sdiff_subset)⟩
        intro x hx
        obtain ⟨y,n⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (a y)).resolve_left n
      simpa only [sdiff_union_self_eq_union] using ((link _).mpr e).2
  have faces (s : Finset V) : s ∈ K' ↔ (s ∈ K ∨ s ⊆ σ ∪ τ) ∧ ¬ σ ⊆ s := by
    rw [defK]
    constructor
    · rintro (⟨a,b⟩ | ⟨α,β,a,b,rfl⟩)
      · exact ⟨Or.inl a,b⟩
      · refine ⟨Or.inr (union_subset_union a.1 b),fun e => a.2 ?_⟩
        intro x hx
        exact (mem_union.mp (e hx)).resolve_right fun y => disjoint_left.mp dis hx (b y)
    · rintro ⟨a | a,b⟩
      · exact Or.inl ⟨a,b⟩
      refine Or.inr ⟨s \ τ, s ∩ τ, ⟨?_,fun e => b (e.trans sdiff_subset)⟩, inter_subset_right, ?_⟩
      · intro x hx
        obtain ⟨y,n⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (a y)).resolve_right n
      · ext x
        simp only [mem_union, mem_sdiff, mem_inter]
        by_cases hx : x ∈ τ <;> simp [hx]
  have hK' : IsComplex K' := by
    intro s a t b
    obtain ⟨c,d⟩ := (faces s).mp a
    exact (faces t).mpr ⟨c.imp (fun e => hK s e t b) (fun e => b.trans e),
      fun e => d (e.trans b)⟩
  have old (s : Finset V) : (s ∈ K ∧ ¬ σ ⊆ s) ↔ (s ∈ K' ∧ ¬ τ ⊆ s) := by
    constructor
    · rintro ⟨a,b⟩
      exact ⟨(faces s).mpr ⟨Or.inl a,b⟩,avoid s a⟩
    · rintro ⟨a,b⟩
      obtain ⟨c | c,d⟩ := (faces s).mp a
      · exact ⟨c,d⟩
      · exact ⟨hK _ ((joinK s).mpr ⟨c,b⟩) _ subset_union_left,d⟩
  have joinK' (s : Finset V) :
      s ∪ τ ∈ K' ↔ s ⊆ σ ∪ τ ∧ ¬ σ ⊆ s := by
    rw [faces]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨subset_union_left.trans (a.resolve_left fun e => avoid _ e subset_union_right),
        fun e => b (e.trans subset_union_left)⟩
    · rintro ⟨a,b⟩
      refine ⟨Or.inr (union_subset a subset_union_right), fun e => b ?_⟩
      intro x hx
      exact (mem_union.mp (e hx)).resolve_right (disjoint_left.mp dis hx)
  have same : stellar K σ v = stellar K' τ v := by
    ext s
    change (s ∈ K ∧ ¬ σ ⊆ s ∨ v ∈ s ∧ s.erase v ∈ K ∧
        ¬ σ ⊆ s.erase v ∧ s.erase v ∪ σ ∈ K) ↔
      (s ∈ K' ∧ ¬ τ ⊆ s ∨ v ∈ s ∧ s.erase v ∈ K' ∧
        ¬ τ ⊆ s.erase v ∧ s.erase v ∪ τ ∈ K')
    rw [old, joinK, joinK']
    refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨a,b,c,d⟩
      exact ⟨((old _).mp ⟨a,b⟩).1,d,c,b⟩
    · rintro ⟨a,b,c,d⟩
      exact ⟨((old _).mpr ⟨a,b⟩).1,d,c,b⟩
  have miss (s) (h : s ∈ N) : ¬ σ ⊆ s := ((faces _).mp (hNK' h)).2
  refine ⟨hK',same,closed_stellar hK σ v,?_,?_,?_⟩
  · intro s a
    exact Or.inl ⟨hNK a,miss s a⟩
  · exact ⟨σ,v,hs,hσ,fun e => miss σ e (Subset.refl _),hv,rfl⟩
  · refine ⟨τ,v,?_,hτ,fun e => ht (hNK e),?_,same⟩
    · refine (faces τ).mpr ⟨Or.inr subset_union_right,fun e => ?_⟩
      obtain ⟨x,hx⟩ := hσ
      exact disjoint_left.mp dis hx (e hx)
    · intro s a e
      rcases ((faces s).mp a).1 with b | b
      · exact hv s b e
      · exact (mem_union.mp (b e)).elim (hv σ hs) hvt
