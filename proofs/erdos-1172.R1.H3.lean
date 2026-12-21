import OMAReductions.R_erdos_1172_R1

-- Relation 3 from @avivorly’s merged proof of erdos-1172 (Left to Solve receipt 90610).
namespace OMA.S_erdos_1172
open Cardinal Ordinal

/- The ordered vertex type and the index type both live in universe zero.
   A lower bound on a type suffices because cut takes the range of an
   embedding and uses the induced order on the range. -/
abbrev V := (ω_ 2 : Ordinal.{0}).ToType
abbrev K := (ω_ 1 : Ordinal.{0}).ToType
abbrev Graph := SimpleGraph V
abbrev VS := Set V
abbrev O := Ordinal.{0}

def lower (G : Graph) (p : V) : VS := {x | x < p ∧ G.Adj x p}
def Hit (G : Graph) (d : O) := ∃ s, G.IsClique s ∧ orderTypeOf s = d
def High (s : VS) (d : O) := d ≤ orderTypeOf s

variable {G b : Graph} {s t : VS} {d : O} {p y z : V}

theorem highMap (hd : High s d) :
    ∃ f : d.ToType → V, StrictMono f ∧ ∀ i, f i ∈ s := by
  have hh : Ordinal.type ((· < ·) : d.ToType → _ → Prop) ≤ orderTypeOf s :=
    (type_toType d).le.trans hd
  obtain ⟨f⟩ := Ordinal.type_le_iff'.mp hh
  exact ⟨fun i => (f i).1, fun _ _ h => (f.map_rel_iff).mpr h, fun i => (f i).2⟩

theorem highOf {α : Type} {r : α → α → Prop} [IsWellOrder α r]
    (f : α → V) (hf : ∀ i j, r i j → f i < f j) (hs : ∀ i, f i ∈ s) :
    High s (Ordinal.type r) :=
  Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone (fun i => (⟨f i, hs i⟩ : s)) hf⟩

theorem highMono (hd : High s d) (h : s ⊆ t) : High t d := by
  obtain ⟨f,hf,hs⟩ := highMap hd
  have a := highOf (s := t) (r := (· < ·)) f (fun _ _ e => hf e) (fun i => h (hs i))
  exact (type_toType d).ge.trans a

theorem cut (hc : G.IsClique s) (hd : High s d) : Hit G d := by
  obtain ⟨f,hf,hs⟩ := highMap hd
  refine ⟨Set.range f, (SimpleGraph.isClique_iff _).mpr
    (((SimpleGraph.isClique_iff _).mp hc).mono (Set.range_subset_iff.mpr hs)), ?_⟩
  let F : ((· < ·) : d.ToType → _ → Prop) ↪r
      ((· < ·) : Set.range f → _ → Prop) :=
    RelEmbedding.ofMonotone (Set.rangeFactorization f) (fun _ _ h => hf h)
  exact (Ordinal.type_eq.mpr ⟨RelIso.ofSurjective F Set.rangeFactorization_surjective⟩).symm.trans
    (type_toType d)

theorem highInsert (hd : High s d) (h : ∀ x ∈ s, x < y) : High (insert y s) (d+1) := by
  obtain ⟨f,hf,hs⟩ := highMap hd
  let g : d.ToType ⊕ Unit → V := Sum.elim f (fun _ => y)
  have a : High (insert y s) (Ordinal.type (Sum.Lex ((· < ·) : d.ToType → _ → Prop)
      (emptyRelation : Unit → Unit → Prop))) := by
    apply highOf g
    · intro i j e
      cases e with
      | inl l => exact hf l
      | inr l => cases l
      | sep i _ => exact h _ (hs i)
    · rintro (i|i)
      · exact Or.inr (hs i)
      · exact Or.inl rfl
  rw [Ordinal.type_sum_lex, Ordinal.type_unit] at a
  change High _ (typeLT d.ToType + 1) at a
  rwa [Ordinal.type_toType] at a

theorem appendTwo (hc : G.IsClique s) (hd : High s d)
    (h : s ⊆ lower G y ∩ lower G z) (hy : y < z) (he : G.Adj y z) :
    Hit G (d+2) := by
  rw [← one_add_one_eq_two, ← add_assoc]
  have c := hc.insert (a := y) (fun x hx _ => (h hx).1.2.symm)
  apply cut (s := insert z (insert y s)) (c.insert ?_)
  · apply highInsert (highInsert hd (fun x hx => (h hx).1.1))
    rintro x (rfl|hx)
    · exact hy
    · exact (h hx).2.1
  · rintro x (rfl|hx) _
    · exact he.symm
    · exact (h hx).2.2.symm

/- Cardinal estimates for the two initial ordinals. -/
noncomputable abbrev k := (ℵ_ 1 : Cardinal.{0})
def Small {α : Type} (A : Set α) := #A ≤ k

theorem k0 : ℵ₀ ≤ k := aleph0_le_aleph _
theorem k1 : 1 ≤ k := one_le_aleph0.trans k0
theorem ksucc : Order.succ k = (ℵ_ 2 : Cardinal.{0}) := by
  unfold k
  rw [succ_aleph, one_add_one_eq_two]

theorem beforeV (a : V) : Small {x | x < a} := by
  have h := Cardinal.lt_ord.mp ((typein_lt_self a).trans_le (ord_aleph 2).ge)
  rw [← ksucc, Order.lt_succ_iff, card_typein] at h
  exact h

theorem beforeK (a : K) : Countable {x // x < a} := by
  have h := Cardinal.lt_ord.mp ((typein_lt_self a).trans_le (ord_aleph 1).ge)
  have he : (ℵ_ 1 : Cardinal.{0}) = Order.succ ℵ₀ := by
    rw [← aleph_zero, succ_aleph, zero_add]
  rw [he, Order.lt_succ_iff, card_typein] at h
  exact mk_le_aleph0_iff.mp h

variable {α β ι : Type}

theorem Small.mono {A B : Set α} (h : Small A) (e : B ⊆ A) : Small B :=
  (mk_le_mk_of_subset e).trans h

theorem Small.union {A B : Set α} (h : Small A) (g : Small B) : Small (A ∪ B) :=
  (mk_union_le A B).trans ((add_le_add h g).trans (add_eq_self k0).le)

theorem smallOne (x : α) : Small {x} := (mk_singleton x).le.trans k1

theorem smallCount {A : Set α} (h : A.Countable) : Small A :=
  (mk_le_aleph0_iff.mpr h.to_subtype).trans k0

theorem smallRange {f : α → β} (h : #α ≤ k) : Small (Set.range f) :=
  mk_range_le.trans h

theorem smallUnion {f : ι → Set α} (hi : #ι ≤ k) (h : ∀ i, Small (f i)) :
    Small (⋃ i, f i) := by
  rcases isEmpty_or_nonempty ι with hh|hh
  · exact (smallCount Set.countable_empty).mono (Set.iUnion_subset fun i => isEmptyElim i)
  · exact (mk_iUnion_le f).trans ((mul_le_mul' hi (ciSup_le h)).trans (mul_eq_self k0).le)

theorem smallIic (a : V) : Small {x | x ≤ a} :=
  ((beforeV a).union (smallOne a)).mono fun x e => lt_or_eq_of_le (show x ≤ a from e)

theorem notSmallV : ¬ Small (Set.univ : VS) := by
  unfold Small
  rw [mk_univ, mk_toType, card_omega, ← ksucc]
  exact (Order.lt_succ k).not_ge

theorem notCountK : ¬ Countable K := by
  rw [← mk_le_aleph0_iff, mk_toType, card_omega]
  exact aleph0_lt_aleph_one.not_ge

theorem aboveV (hs : Small s) : ∃ p : V, ∀ x ∈ s, x < p := by
  obtain ⟨p,_,hp⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ ⋃ x : s, {a | a ≤ x.val}
    from fun e => notSmallV ((smallUnion hs (fun i => smallIic i.val)).mono e))
  exact ⟨p, fun x hx => lt_of_not_ge fun l => hp (Set.mem_iUnion.mpr ⟨⟨x,hx⟩, l⟩)⟩

theorem aboveK (s : Set K) (hs : s.Countable) : ∃ p : K, ∀ x ∈ s, x < p := by
  have := hs.to_subtype
  have hc : (⋃ x : s, {a | a ≤ x.val}).Countable := by
    apply Set.countable_iUnion
    intro i
    have hi : {a | a < i.val}.Countable := Set.countable_coe_iff.mp (beforeK _)
    exact (hi.insert i.val).mono fun _ h => (lt_or_eq_of_le h).symm
  obtain ⟨p,_,hp⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ ⋃ x : s, {a | a ≤ x.val} by
    intro e
    have hn := mk_le_aleph0_iff.mpr (hc.mono e).to_subtype
    rw [mk_univ] at hn
    exact notCountK (mk_le_aleph0_iff.mp hn))
  exact ⟨p, fun x hx => lt_of_not_ge fun l => hp (Set.mem_iUnion.mpr ⟨⟨x,hx⟩, l⟩)⟩

/- S has room below each point for strict bounds on countable families.
   Big T says that T escapes every diagonal union of small sets. -/
def S : VS := {p | ∀ s : VS, s.Countable → (∀ x ∈ s, x < p) →
  ∃ t, t < p ∧ ∀ x ∈ s, x < t}

abbrev Pool := V → Set VS
abbrev Cover := V → VS
def Slim (f : Cover) := ∀ i, Small (f i)
def Free (f : Cover) (p : V) := ∀ i, i < p → p ∉ f i
def Big (T : VS) := ∀ f, Slim f → ∃ p ∈ T, Free f p

theorem smallEmpty : Small (∅ : Set α) := smallCount Set.countable_empty

theorem Big.exists {T : VS} (h : Big T) : ∃ p, p ∈ T := by
  obtain ⟨p,hp,_⟩ := h (fun _ => ∅) (fun _ => smallEmpty)
  exact ⟨p,hp⟩

theorem Big.trim {T : VS} (h : Big T) {f : Cover} (hf : Slim f) :
    Big {p ∈ T | Free f p} := by
  intro g hg
  obtain ⟨p,hp,e⟩ := h (fun i => f i ∪ g i) (fun i => (hf i).union (hg i))
  exact ⟨p, ⟨hp, fun i l a => e i l (Or.inl a)⟩, fun i l a => e i l (Or.inr a)⟩

theorem recur {I A : Type} [LinearOrder I] [WellFoundedLT I]
    (Q : (i : I) → ({x // x < i} → A) → A → Prop)
    (h : ∀ i g, ∃ a, Q i g a) :
    ∃ f : I → A, ∀ i, Q i (fun j => f j.val) (f i) := by
  classical
  let F (i : I) (g : ∀ j : I, j < i → A) := (h i (fun j => g j.val j.property)).choose
  let f := wellFounded_lt.fix (C := fun _ : I => A) F
  refine ⟨f, fun i => ?_⟩
  have e : f i = F i (fun j _ => f j) := WellFounded.fix_eq _ _ _
  rw [e]
  exact (h i (fun j => f j.val)).choose_spec

/- Build an increasing K-sequence. Each new value bounds everything
   forbidden at or below any preceding value. Its least strict upper
   bound then belongs to S and escapes the given diagonal union. -/
theorem bigS : Big S := by
  intro f hf
  let U (x : V) := {i | i ≤ x} ∪ ⋃ i : {i // i ≤ x}, f i.val
  have hu (x : V) : Small (U x) :=
    (smallIic x).union (smallUnion (smallIic x) (fun i => hf i.val))
  obtain ⟨a,ha⟩ := recur (fun i : K => fun g x => ∀ j, ∀ y ∈ U (g j), y < x) (by
    intro i g
    have := beforeK i
    obtain ⟨x,hx⟩ := aboveV (smallUnion (mk_le_aleph0.trans k0) (fun j => hu (g j)))
    exact ⟨x, fun j y h => hx y (Set.mem_iUnion.mpr ⟨j,h⟩)⟩)

  have am : StrictMono a := fun i j l => ha j ⟨i,l⟩ (a i) (Or.inl (show a i ≤ a i from le_rfl))
  obtain ⟨p,hp,hm⟩ := wellFounded_lt.has_min {p | ∀ i, a i < p} (by
    obtain ⟨x,hx⟩ := aboveV (smallRange (f := a) (by rw [mk_toType,card_omega]))
    exact ⟨x, fun i => hx _ (Set.mem_range_self i)⟩)
  have co (x : V) (l : x < p) : ∃ i, x ≤ a i := by
    by_contra! h
    exact hm x h l
  refine ⟨p, ?_, ?_⟩
  · intro s hs l
    have := hs.to_subtype
    choose g hg using fun x : s => co x.val (l x.val x.property)
    obtain ⟨j,hj⟩ := aboveK _ (Set.countable_range g)
    exact ⟨a j,hp j, fun x hx =>
      (hg ⟨x,hx⟩).trans_lt (am (hj _ (Set.mem_range_self (f := g) (⟨x,hx⟩ : s))))⟩
  · intro x l e
    obtain ⟨i,hi⟩ := co x l
    obtain ⟨j,hj⟩ := aboveK _ (Set.countable_singleton i)
    have h : p < a j := ha j ⟨i,hj _ rfl⟩ p (Or.inr (Set.mem_iUnion.mpr ⟨⟨x,hi⟩, e⟩))
    exact h.not_ge (hp j).le

/- Tests in P i become usable strictly after i. Near describes properties
   valid below p on one test containing p. Pos requires a witness below
   p on every such test. The extra tests in System are used later to
   ensure compatibility with new labels. -/
abbrev Pred := V → VS → Prop
def Earlier (P : Pool) (p : V) : Set VS := ⋃ i : {i // i < p}, P i.val
def Basic (P : Pool) (p : V) (A : VS) := A ∈ Earlier P p ∧ p ∈ A
def Near (P : Pool) (p : V) (Q : V → Prop) :=
  ∃ A, Basic P p A ∧ ∀ x, x < p → x ∈ A → Q x
def Pos (P : Pool) (p : V) (X : VS) :=
  p ∈ S ∧ ∀ A, Basic P p A → ∃ x, x < p ∧ x ∈ A ∧ x ∈ X

/- At a pass the input to the child is restricted to blue neighbours.
   A step uses either direct children or children reached via a pass.
   D starts at a single leaf. W asks for unboundedly many finite powers. -/
def pass (P : Pool) (b : Graph) (F : Pred) : Pred :=
  fun p X => Pos P p {t | F t (X ∩ lower b p)}
def step (P : Pool) (b : Graph) (F : Pred) : Pred :=
  fun p X => Pos P p {t | ¬ F t (lower b p) ∧ F t X} ∨
    Pos P p {t | t ∈ lower b p ∧ pass P b F t X}
def D (P : Pool) (b : Graph) : ℕ → Pred
  | 0 => fun t X => t ∈ X
  | n+1 => step P b (D P b n)
def W (P : Pool) (b : Graph) : Pred :=
  fun p X => ∀ m : ℕ, ∃ n, m ≤ n ∧ D P b (n+1) p X
def H (P : Pool) (b : Graph) := step P b (W P b)

def Mask (b : Graph) (q : V) (A : VS) :=
  ∃ s : VS, s.Countable ∧ (∀ x ∈ s, x ≤ q) ∧ A = {x | ∀ i ∈ s, x ∈ lower b i}

def ban (P : Pool) (b : Graph) (t : V) (n : ℕ) (A : VS) : VS :=
  {y | ¬ D P b n t (A ∩ lower b y)}
def boundTest (P : Pool) (b : Graph) (t : V) (m : ℕ) : VS :=
  {y | ∀ n, m ≤ n → ¬ D P b (n+1) t (lower b y)}
def safeTest (b : Graph) (t : V) (A : VS) : VS :=
  {y | ∀ x ∈ A, x ∈ lower b t → x ∉ lower b y}

structure System (b : Graph) (P : Pool) : Prop where
  size : ∀ i, Small (P i)
  tail : ∀ i, {x | i < x} ∈ P i
  edge : ∀ i, {x | i ∈ lower b x} ∈ P i
  closed : ∀ i (s : Set VS), s.Countable → s ⊆ Earlier P i → ⋂₀ s ∈ P i
  test : ∀ q t, t ≤ q → ∀ n A, Mask b q A → ban P b t n A ∈ P q
  bound : ∀ t m, boundTest P b t m ∈ P t
  safe : ∀ t A, A ∈ Earlier P t → safeTest b t A ∈ P t

variable {P R : Pool} {A B X Y Z : VS} {F : Pred} {Q Q' : V → Prop}

theorem reg {i : V} (l : i < p) (h : A ∈ P i) : A ∈ Earlier P p :=
  Set.mem_iUnion.mpr ⟨⟨i,l⟩,h⟩

theorem basicOf {i : V} (l : i < p) (h : A ∈ P i) (e : p ∈ A) : Basic P p A :=
  ⟨reg l h,e⟩

theorem Basic.near (h : Basic P p A) : Near P p (fun x => x ∈ A) :=
  ⟨A,h,fun _ _ e => e⟩

theorem Near.imp (h : Near P p Q) (e : ∀ x, x < p → Q x → Q' x) : Near P p Q' := by
  obtain ⟨A,ha,f⟩ := h
  exact ⟨A,ha,fun x l a => e x l (f x l a)⟩

theorem System.up (sys : System b P) {i : V} (l : i < p) : Near P p (fun x => i < x) :=
  (basicOf l (sys.tail i) l).near

theorem System.allNear (sys : System b P) (sp : p ∈ S) [Countable ι]
    {f : ι → V → Prop} (h : ∀ i, Near P p (f i)) : Near P p (fun x => ∀ i, f i x) := by
  choose a ha ga using h
  choose j hj using fun i => Set.mem_iUnion.mp (ha i).1
  obtain ⟨q,hq,l⟩ := sp _ (Set.countable_range (fun i => (j i).val)) (by
    rintro _ ⟨i,rfl⟩
    exact (j i).property)
  have cl := sys.closed q _ (Set.countable_range a) (by
    rintro _ ⟨i,rfl⟩
    exact reg (l _ (Set.mem_range_self i)) (hj i))
  refine ⟨_,basicOf hq cl ?_,fun x hxp hx i => ga i x hxp
    (Set.mem_sInter.mp hx _ (Set.mem_range_self i))⟩
  apply Set.mem_sInter.mpr
  rintro _ ⟨i,rfl⟩
  exact (ha i).2

theorem System.both (sys : System b P) (sp : p ∈ S) (h : Near P p Q)
    (e : Near P p Q') : Near P p (fun x => Q x ∧ Q' x) := by
  let f : Bool → V → Prop := fun i => if i then Q else Q'
  have a : ∀ i, Near P p (f i) := by
    rintro (_|_)
    · exact e
    · exact h
  exact (sys.allNear sp a).imp (fun _ _ g => ⟨g true, g false⟩)

theorem Basic.push (h : Basic P p A) (sys : System b P) (sp : p ∈ S) :
    Near P p (fun x => Basic P x A) := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h.1
  exact (sys.both sp (sys.up i.property) h.near).imp fun _ _ e => basicOf e.1 hi e.2

theorem Near.push (h : Near P p Q) (sys : System b P) (sp : p ∈ S) :
    Near P p (fun x => Near P x Q) := by
  obtain ⟨A,ha,f⟩ := h
  exact (ha.push sys sp).imp fun _ l a => ⟨A,a,fun _ m e => f _ (m.trans l) e⟩

theorem Pos.pick (h : Pos P p X) (a : Near P p Q) :
    ∃ x, x < p ∧ x ∈ X ∧ Q x := by
  obtain ⟨A,ha,f⟩ := a
  obtain ⟨x,l,hx,e⟩ := h.2 A ha
  exact ⟨x,l,e,f x l hx⟩

theorem System.triv (sys : System b P) (sp : p ∈ S) :
    Near P p (fun _ => True) := by
  obtain ⟨i,hi,_⟩ := sp ∅ Set.countable_empty (by simp)
  exact (sys.up hi).imp (fun _ _ _ => trivial)

theorem Pos.mono (h : Pos P p X) (e : ∀ x, x < p → x ∈ X → x ∈ Y) : Pos P p Y := by
  refine ⟨h.1, fun A ha => ?_⟩
  obtain ⟨x,l,a,hx⟩ := h.2 _ ha
  exact ⟨x,l,a,e x l hx⟩

theorem avoid (sp : p ∈ S) (h : ¬ Pos P p X) : Near P p (fun x => x ∉ X) := by
  unfold Pos at h
  have e : ¬ ∀ A, Basic P p A → ∃ x, x < p ∧ x ∈ A ∧ x ∈ X := fun he => h ⟨sp,he⟩
  push Not at e
  exact e

theorem Pos.keep (h : Pos P p X) (sys : System b P) (a : Near P p Q)
    (e : ∀ x, x < p → x ∈ X → Q x → x ∈ Y) : Pos P p Y := by
  refine ⟨h.1, fun A ha => ?_⟩
  obtain ⟨x,l,hx,m,g⟩ := h.pick (sys.both h.1 ha.near a)
  exact ⟨x,l,m,e x l hx g⟩

theorem Pos.split (h : Pos P p X) (sys : System b P)
    (e : ∀ x, x < p → x ∈ X → x ∈ Y ∨ x ∈ Z) : Pos P p Y ∨ Pos P p Z := by
  by_cases hy : Pos P p Y
  · exact Or.inl hy
  · exact Or.inr (h.keep sys (avoid h.1 hy) (fun x l hx a => (e x l hx).resolve_left a))

/- Locality up to a stage. These lemmas let the recursion defining P
   evaluate the finite predicates using any completion of the past. -/
def Agree (P R : Pool) (p : V) := ∀ i, i < p → P i = R i

theorem Agree.down (h : Agree P R p) (l : y ≤ p) : Agree P R y :=
  fun i e => h i (e.trans_le l)

theorem Agree.earlier (h : Agree P R p) : Earlier P p = Earlier R p := by
  have he : (fun i : {i // i < p} => P i.val) = (fun i => R i.val) :=
    funext (fun i => h _ i.property)
  exact congrArg Set.iUnion he

theorem Agree.pos (h : Agree P R p) (e : ∀ i, i < p → (i ∈ X ↔ i ∈ Y)) :
    Pos P p X ↔ Pos R p Y := by
  unfold Pos Basic
  rw [h.earlier]
  constructor
  · rintro ⟨sp,f⟩
    refine ⟨sp, fun A a => ?_⟩
    obtain ⟨i,l,g,x⟩ := f A a
    exact ⟨i,l,g,(e i l).mp x⟩
  · rintro ⟨sp,f⟩
    refine ⟨sp, fun A a => ?_⟩
    obtain ⟨i,l,g,x⟩ := f A a
    exact ⟨i,l,g,(e i l).mpr x⟩

theorem Agree.fin (h : Agree P R p) (b : Graph) (n : ℕ) :
    ∀ t, t ≤ p → ∀ X, D P b n t X ↔ D R b n t X := by
  induction n with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ n ih =>
    intro t l X
    unfold D step
    apply or_congr
    · apply (h.down l).pos
      intro i e
      exact and_congr (not_congr (ih i (e.le.trans l) _)) (ih i (e.le.trans l) _)
    · apply (h.down l).pos
      intro i e
      apply and_congr Iff.rfl
      apply (h.down (e.le.trans l)).pos
      intro j m
      exact ih j ((m.trans e).le.trans l) _

theorem Small.image {A : Set α} (ha : Small A) (f : α → β) : Small (f '' A) :=
  mk_image_le.trans ha

/- The only use of GCH in the construction is the instance at zero. -/
theorem Small.seq (h : GCH) {A : Set α} (ha : Small A) :
    Small {s : Set α | s.Countable ∧ s ⊆ A} := by
  have eq : (2 : Cardinal.{0}) ^ ℵ₀ = k := by
    have he := h 0
    rw [aleph_zero, Order.succ_eq_add_one, zero_add] at he
    exact he
  have e : #(ℕ → A) ≤ k := by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
    refine (power_le_power_right (c := ℵ₀) ha).trans ?_
    rw [← eq, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]
  let F (f : ℕ → A) := Set.range fun n => (f n).val
  apply ((smallOne (∅ : Set α)).union (smallRange (f := F) e)).mono
  rintro s ⟨hc,hs⟩
  by_cases he : s.Nonempty
  · obtain ⟨f,rfl⟩ := hc.exists_eq_range he
    exact Or.inr ⟨fun n => ⟨f n,hs (Set.mem_range_self n)⟩,rfl⟩
  · exact Or.inl (Set.ext (fun x => ⟨fun e => (he ⟨x,e⟩).elim, fun e => e.elim⟩))

theorem masksSmall (h : GCH) (b : Graph) (p : V) : Small {A | Mask b p A} := by
  apply ((smallIic p).seq h |>.image (fun s => {x | ∀ i ∈ s, x ∈ lower b i})).mono
  rintro A ⟨s,hc,l,rfl⟩
  exact ⟨s,⟨hc,fun i hi => l i hi⟩,rfl⟩

abbrev Piece := {A : Set VS // Small A}

def Stage (b : Graph) (P : Pool) (p : V) (C : Set VS) :=
  {x | p < x} ∈ C ∧ {x | p ∈ lower b x} ∈ C ∧
  (∀ s : Set VS, s.Countable → s ⊆ Earlier P p → ⋂₀ s ∈ C) ∧
  (∀ t, t ≤ p → ∀ n A, Mask b p A → ban P b t n A ∈ C) ∧
  (∀ m, boundTest P b p m ∈ C) ∧
  (∀ A, A ∈ Earlier P p → safeTest b p A ∈ C)

theorem makeStage (h : GCH) (b : Graph) (P : Pool) (p : V)
    (hp : Small (Earlier P p)) : ∃ c : Piece, Stage b P p c.val := by
  have hn : #ℕ ≤ k := mk_nat.le.trans k0
  have ht : Small (⋃ t : {t // t ≤ p}, ⋃ n : ℕ,
      (ban P b t.val n) '' {A | Mask b p A}) :=
    smallUnion (smallIic p) (fun _ => smallUnion hn (fun _ => (masksSmall h b p).image _))
  have hh := (smallOne {x | p < x}).union ((smallOne {x | p ∈ lower b x}).union
    (((hp.seq h).image (fun s => ⋂₀ s)).union (ht.union
      ((smallRange (f := boundTest P b p) hn).union (hp.image (safeTest b p))))))
  refine ⟨⟨_,hh⟩,Or.inl rfl,Or.inr (Or.inl rfl),?_,?_,?_,?_⟩
  · exact fun s a e => Or.inr (Or.inr (Or.inl ⟨s,⟨a,e⟩,rfl⟩))
  · intro t l n A a
    exact Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion₂.mpr
      ⟨⟨t,l⟩,n,A,a,rfl⟩))))
  · exact fun m => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_range_self m)))))
  · exact fun A a => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A,a,rfl⟩))))

theorem setup (h : GCH) (b : Graph) : ∃ P, System b P := by
  classical
  let pre (p : V) (g : {x // x < p} → Piece) : Pool :=
    fun i => if l : i < p then (g ⟨i,l⟩).val else ∅
  have he (p : V) (g : {x // x < p} → Piece) : Small (Earlier (pre p g) p) := by
    apply smallUnion (beforeV p)
    intro i
    unfold pre
    split
    · exact (g i).property
    · exact smallEmpty
  obtain ⟨f,hf⟩ := recur (fun p g (c : Piece) => Stage b (pre p g) p c.val)
    (fun p g => makeStage h b _ p (he p g))
  let P : Pool := fun i => (f i).val
  have st (p : V) : Stage b P p (P p) := by
    let R := pre p (fun i => f i.val)
    have a : Agree P R p := by
      intro i l
      simp only [R,pre,dif_pos l,P]
    obtain ⟨u,v,w,x,y,z⟩ := hf p
    refine ⟨u,v,?_,?_,?_,?_⟩
    · rw [a.earlier]
      exact w
    · intro t l n A m
      have e : ban P b t n A = ban R b t n A :=
        Set.ext fun _ => not_congr (a.fin b n t l _)
      rw [e]
      exact x t l n A m
    · intro m
      have e : boundTest P b p m = boundTest R b p m := by
        apply Set.ext
        intro i
        unfold boundTest
        simp only [Set.mem_ofPred_eq,a.fin b _ p le_rfl]
      rw [e]
      exact y m
    · rw [a.earlier]
      exact z
  exact ⟨P, fun i => (f i).property, fun i => (st i).1, fun i => (st i).2.1,
    fun i => (st i).2.2.1, fun i => (st i).2.2.2.1,
    fun i => (st i).2.2.2.2.1, fun i => (st i).2.2.2.2.2⟩

/- Large homogeneous sets, reflection, and common blue neighbours. -/
def Thin (G : Graph) := ∀ X, G.IsClique X → Small X

theorem thinOf (h : ¬ Hit G d) (hd : d.card ≤ k) : Thin G := by
  intro X hx
  by_contra e
  have ee : k < #X := lt_of_not_ge e
  apply h
  apply cut hx
  have q := Cardinal.lt_ord.mpr (hd.trans_lt ee)
  exact q.le.trans (Cardinal.ord_le.mpr (Ordinal.card_type ((· < ·) : X → _ → Prop)).ge)

theorem increasingClique (h : ∀ x ∈ X, ∀ y ∈ X, x < y → G.Adj x y) :
    G.IsClique X := by
  apply (SimpleGraph.isClique_iff _).mpr
  intro x hx y hy e
  rcases lt_or_gt_of_ne e with l|l
  · exact h x hx y hy l
  · exact (h y hy x hx l).symm

/- For a fixed test A, failures witnessed by A form a clique in the
   other colour. Thus all failures are covered diagonally. -/
theorem reflectBig (sys : System b P) (hg : Thin Gᶜ)
    (ht : Big X) (hs : X ⊆ S) : Big {p ∈ X | Pos P p (X ∩ lower G p)} := by
  let bad (A : VS) : VS :=
    {p | p ∈ X ∧ p ∈ A ∧ ∀ x, x < p → x ∈ A → x ∉ X ∩ lower G p}
  have small (A : VS) : Small (bad A) := by
    apply hg
    apply increasingClique
    intro x hx y hy l
    exact (SimpleGraph.compl_adj _ _ _).mpr ⟨l.ne,fun e =>
      hy.2.2 x l hx.2.1 ⟨hx.1,l,e⟩⟩
  let f : Cover := fun i => ⋃ A : P i, bad A.val
  have hf : Slim f := fun i => smallUnion (sys.size i) (fun A => small A.val)
  intro g hg'
  obtain ⟨p,⟨hp,hf'⟩,hfree⟩ := ht.trim hf g hg'
  refine ⟨p,⟨hp,?_⟩,hfree⟩
  by_contra e
  obtain ⟨A,⟨a,u⟩,w⟩ := avoid (hs hp) e
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp a
  exact hf' _ i.property (Set.mem_iUnion.mpr ⟨⟨A,hi⟩,hp,u,w⟩)

theorem reflect (sys : System b P) (hg : Thin Gᶜ)
    (ht : Big X) (hs : X ⊆ S) : ∃ p ∈ X, Pos P p (X ∩ lower G p) :=
  (reflectBig sys hg ht hs).exists

theorem cliqueBySeq {I : Type} [LinearOrder I] (f : I → V)
    (h : ∀ i j, i < j → G.Adj (f i) (f j)) : G.IsClique (Set.range f) := by
  apply (SimpleGraph.isClique_iff _).mpr
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
  rcases lt_or_gt_of_ne (show i ≠ j from fun l => e (congrArg f l)) with l|l
  · exact h i j l
  · exact (h j i l).symm

theorem blueSmall (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2)) (e : p ∈ lower b y) :
    ¬ Pos P p (lower b p ∩ lower b y) := by
  intro hp
  let X := lower b p ∩ lower b y
  have q (i : K) (g : {j // j < i} → V) :
      ∃ x, x ∈ X ∧ ∀ j, g j < p → g j ∈ lower b p → g j ∈ lower b x := by
    have := beforeK i
    let Q (j : {j // j < i}) (x : V) := g j < p → g j ∈ lower b p → g j ∈ lower b x
    have hn (j) : Near P p (Q j) := by
      by_cases h : g j ∈ lower b p
      · exact (basicOf h.1 (sys.edge (g j)) h).near.imp (fun _ _ a _ _ => a)
      · exact (sys.triv hp.1).imp (fun _ _ _ _ a => (h a).elim)
    obtain ⟨x,_,hx,hy⟩ := hp.pick (sys.allNear hp.1 hn)
    exact ⟨x,hx,hy⟩
  obtain ⟨f,hf⟩ := recur (fun i : K => fun g x =>
    x ∈ X ∧ ∀ j, g j < p → g j ∈ lower b p → g j ∈ lower b x) q
  have h (i j : K) (l : i < j) : f i ∈ lower b (f j) :=
    (hf j).2 ⟨i,l⟩ (hf i).1.1.1 (hf i).1.1
  apply hb
  apply appendTwo (cliqueBySeq f (fun i j l => (h i j l).2)) _ _ e.1 e.2
  · have ht := highOf (s := Set.range f) (r := (· < ·)) f
      (fun i j l => (h i j l).1) (fun i => Set.mem_range_self i)
    exact (type_toType _).ge.trans ht
  · exact Set.range_subset_iff.mpr (fun i => (hf i).1)

theorem rich (hb : Thin bᶜ) (hx : Big X) (hs : X ⊆ S) :
    ∃ p ∈ X, ¬ Small {y | p ∈ lower b y} := by
  by_contra! bad
  have hns : ¬ Small X := by
    intro h
    obtain ⟨p,hp,free⟩ := hx (fun _ => X) (fun _ => h)
    obtain ⟨i,l,_⟩ := hs hp ∅ Set.countable_empty (by simp)
    exact free i l hp
  let A (x : V) := {y | y ≤ x} ∪ {y | x ∈ X ∧ x ∈ lower b y}
  have sm (x : V) : Small (A x) := by
    apply (smallIic x).union
    by_cases a : x ∈ X
    · exact (bad x a).mono (fun _ m => m.2)
    · exact smallEmpty.mono (fun _ m => (a m.1).elim)
  obtain ⟨f,hf⟩ := recur (fun i : V => fun g x => x ∈ X ∧ ∀ j, x ∉ A (g j)) (by
    intro i g
    obtain ⟨x,hx,he⟩ := Set.not_subset.mp (show ¬ X ⊆ ⋃ j, A (g j) from
      fun h => hns ((smallUnion (beforeV i) (fun j => sm (g j))).mono h))
    exact ⟨x,hx,fun j u => he (Set.mem_iUnion.mpr ⟨j,u⟩)⟩)
  have l : StrictMono f := fun i j e => lt_of_not_ge (fun a => (hf j).2 ⟨i,e⟩ (Or.inl a))
  have c : bᶜ.IsClique (Set.range f) := by
    apply cliqueBySeq
    intro i j e
    exact (SimpleGraph.compl_adj _ _ _).mpr ⟨(l e).ne, fun a =>
      (hf j).2 ⟨i,e⟩ (Or.inr ⟨(hf i).1,l e,a⟩)⟩
  have hh := (mk_le_of_injective (f := Set.rangeFactorization f) (by
    intro x y e
    exact l.injective (congrArg Subtype.val e))).trans (show #(Set.range f) ≤ k from hb _ c)
  exact notSmallV ((mk_univ (α := V)).le.trans hh)

/- Predicate laws. Binary splitting suffices even at the limit W. -/
structure Laws (P : Pool) (F : Pred) : Prop where
  some : ∀ {p X}, F p X → ∃ x, x ≤ p ∧ x ∈ X
  mono : ∀ {p X Y}, F p X → X ⊆ Y → F p Y
  split : ∀ {p X Y Z}, F p X → (∀ x, x ≤ p → x ∈ X → x ∈ Y ∨ x ∈ Z) → F p Y ∨ F p Z
  keep : ∀ {p X A}, F p X → Basic P p A → F p (X ∩ A)

def mix (P : Pool) (C : V → V → Prop) (M : V → VS) (F : Pred) : Pred :=
  fun p X => Pos P p {t | C p t ∧ F t (X ∩ M p)}

theorem Laws.mix (h : Laws P F) (sys : System b P) (C : V → V → Prop) (M : V → VS) :
    Laws P (OMA.S_erdos_1172.mix P C M F) := by
  unfold OMA.S_erdos_1172.mix
  constructor
  · intro p X e
    obtain ⟨i,l,⟨_,hi⟩,_⟩ := e.pick (sys.triv e.1)
    obtain ⟨x,m,a⟩ := h.some hi
    exact ⟨x,m.trans l.le,a.1⟩
  · intro p X Y e a
    exact e.mono fun _ _ m => ⟨m.1,h.mono m.2 (fun _ u => ⟨a u.1,u.2⟩)⟩
  · intro p X Y Z e a
    apply e.split sys
    intro i l hi
    rcases h.split (Y := Y ∩ M p) (Z := Z ∩ M p) hi.2 (by
      intro x m hx
      rcases a x (m.trans l.le) hx.1 with g|g
      · exact Or.inl ⟨g,hx.2⟩
      · exact Or.inr ⟨g,hx.2⟩) with g|g
    · exact Or.inl ⟨hi.1,g⟩
    · exact Or.inr ⟨hi.1,g⟩
  · intro p X A e a
    apply e.keep sys (a.push sys e.1)
    intro i _ hi m
    exact ⟨hi.1,h.mono (h.keep hi.2 m) (fun _ u => ⟨⟨u.1.1,u.2⟩,u.1.2⟩)⟩

theorem lawsPass (sys : System b P) (h : Laws P F) : Laws P (pass P b F) := by
  have e : pass P b F = mix P (fun _ _ => True) (lower b) F := by
    funext p X
    simp [mix,pass]
  rw [e]
  exact h.mix sys _ _

theorem stackLaws (sys : System b P) (h : Laws P F) (C : V → V → Prop) :
    Laws P (fun p X => Pos P p {t | C p t ∧ F t X}) := by
  have e : mix P C (fun _ => Set.univ) F = (fun p X => Pos P p {t | C p t ∧ F t X}) := by
    funext p X
    simp [mix]
  rw [← e]
  exact h.mix sys _ _

theorem Laws.alt {J : Pred} (h : Laws P F) (g : Laws P J) :
    Laws P (fun p X => F p X ∨ J p X) := by
  constructor
  · intro p X e
    exact e.elim h.some g.some
  · intro p X Y e a
    exact e.imp (fun u => h.mono u a) (fun u => g.mono u a)
  · intro p X Y Z e a
    rcases e with m|m
    · exact (h.split m a).imp Or.inl Or.inl
    · exact (g.split m a).imp Or.inr Or.inr
  · intro p X A e a
    exact e.imp (fun u => h.keep u a) (fun u => g.keep u a)

theorem lawsStep (sys : System b P) (h : Laws P F) : Laws P (step P b F) :=
  (stackLaws sys h (fun p t => ¬ F t (lower b p))).alt
    (stackLaws sys (lawsPass sys h) (fun p t => t ∈ lower b p))

theorem lawsD (sys : System b P) (n : ℕ) : Laws P (D P b n) := by
  induction n with
  | zero =>
    exact ⟨fun {p _} h => ⟨p,le_rfl,h⟩,fun h e => e h,fun h e => e _ le_rfl h,
      fun h e => ⟨h,e.2⟩⟩
  | succ n ih => exact lawsStep sys ih

theorem wFail (e : ¬ W P b p X) : ∃ m, ∀ n, m ≤ n → ¬ D P b (n+1) p X := by
  unfold W at e
  push Not at e
  exact e

theorem lawsW (sys : System b P) : Laws P (W P b) := by
  constructor
  · intro p X e
    obtain ⟨n,_,a⟩ := e 0
    exact (lawsD sys _).some a
  · intro p X Y e a m
    obtain ⟨n,l,g⟩ := e m
    exact ⟨n,l,(lawsD sys _).mono g a⟩
  · intro p X Y Z e a
    by_cases f : W P b p Y
    · exact Or.inl f
    obtain ⟨m,hm⟩ := wFail f
    right
    intro i
    obtain ⟨n,l,g⟩ := e (max m i)
    exact ⟨n,(le_max_right _ _).trans l,((lawsD sys _).split g a).resolve_left
      (hm n ((le_max_left _ _).trans l))⟩
  · intro p X A e a m
    obtain ⟨n,l,g⟩ := e m
    exact ⟨n,l,(lawsD sys _).keep g a⟩

theorem lawsH (sys : System b P) : Laws P (H P b) := lawsStep sys (lawsW sys)

theorem passFail (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2)) (h : Laws P F)
    (e : p ∈ lower b y) : ¬ pass P b F p (lower b y) := by
  intro a
  obtain ⟨A,ha,f⟩ := avoid a.1 (blueSmall sys hb e)
  obtain ⟨i,l,hi,u⟩ := a.pick (ha.push sys a.1)
  obtain ⟨x,m,hx⟩ := h.some (h.keep hi u)
  exact f x (m.trans_lt l) hx.2 ⟨hx.1.2,hx.1.1⟩

/- Often Q means that on S the failures have a diagonal cover.
   The two applications of reflection in oftenStep produce first a
   supply of passing records, then a witness for the stack. -/
def Often (Q : V → Prop) := ∃ f, Slim f ∧ ∀ p ∈ S, Free f p → Q p

theorem Often.big (a : Often Q) : Big {p ∈ S | Q p} := by
  obtain ⟨f,hf,u⟩ := a
  intro g hg
  obtain ⟨p,⟨sp,w⟩,e⟩ := bigS.trim hf g hg
  exact ⟨p,⟨sp,u p sp w⟩,e⟩

theorem oftenOf (h : ∀ T, Big T → T ⊆ S → ∃ p ∈ T, Q p) : Often Q := by
  by_contra e
  have bad : Big {p ∈ S | ¬ Q p} := by
    intro f hf
    by_contra g
    apply e
    refine ⟨f,hf,fun p sp w => ?_⟩
    by_contra u
    exact g ⟨p,⟨sp,u⟩,w⟩
  obtain ⟨p,hp,u⟩ := h _ bad (fun _ a => a.1)
  exact hp.2 u

theorem oftenStep (sys : System b P) (hr : Thin bᶜ) (h : Laws P F)
    (e : Often (fun p => F p Set.univ)) :
    Often (fun p => step P b F p Set.univ) := by
  apply oftenOf
  intro T ht hs
  obtain ⟨f,hf,u⟩ := e
  let U := {p ∈ T | Free f p}
  have hu : Big U := ht.trim hf
  have us : U ⊆ S := fun _ g => hs g.1
  let Z := {p ∈ U | Pos P p (U ∩ lower b p)}
  have hz : Big Z := reflectBig sys hr hu us
  obtain ⟨p,hp,a⟩ := reflect sys hr hz (fun _ g => us g.1)
  by_contra g
  refine g ⟨p,hp.1.1,Or.inr (a.mono ?_)⟩
  intro t _ m
  refine ⟨m.2,?_⟩
  have r : ¬ Pos P t {x | ¬ F x (lower b t) ∧ F x Set.univ} :=
    fun r => g ⟨t,m.1.1.1,Or.inl r⟩
  apply (m.1.2.split sys (Y := {x | ¬ F x (lower b t) ∧ F x Set.univ})
    (Z := {x | F x (Set.univ ∩ lower b t)}) ?_).resolve_left r
  intro i _ hi
  by_cases z : F i (lower b t)
  · exact Or.inr (h.mono z (fun _ b => ⟨trivial,b⟩))
  · exact Or.inl ⟨z,u i (us hi.1) hi.1.2⟩

theorem available (sys : System b P) (hr : Thin bᶜ) :
    Big {p ∈ S | H P b p Set.univ} := by
  have a (n : ℕ) : Often (fun p => D P b n p Set.univ) := by
    induction n with
    | zero => exact ⟨fun _ => ∅, fun _ => smallEmpty, fun _ _ _ => Set.mem_univ _⟩
    | succ n ih => exact oftenStep sys hr (lawsD sys n) ih
  apply Often.big
  apply oftenStep sys hr (lawsW sys)
  choose f hf u using a
  refine ⟨fun i => ⋃ n, f n i, fun i => smallUnion (mk_nat.le.trans k0)
    (fun n => hf n i),fun p sp w m => ⟨m,le_rfl,?_⟩⟩
  exact u (m+1) p sp (fun i l e => w i l (Set.mem_iUnion.mpr ⟨m+1,e⟩))

/- Interleaving. Each node has a label, a requested level and a set T
   of allowed later labels. The weight is the desired order type. At
   a nonleaf, the n-th request asks for a child of weight at least need.
   The n-th request at the limit allows a larger finite power. -/
inductive Level where
  | fin (n : ℕ)
  | lim
  | top

structure Node where
  p : V
  r : Level
  T : VS

abbrev NS := Set Node
def Leaf (v : Node) := v.r = Level.fin 0

noncomputable def weight : Level → O
  | .fin n => ω_ 1 ^ (n : O)
  | .lim => ω_ 1 ^ (ω + 1)
  | .top => ω_ 1 ^ (ω + 2)

noncomputable def need : Level → ℕ → O
  | .fin 0, _ => 0
  | .fin (m+1), _ => ω_ 1 ^ (m : O)
  | .lim, n => ω_ 1 ^ (n : O)
  | .top, _ => ω_ 1 ^ (ω+1)

def Legal (U : NS) (v : Node) (n : ℕ) (Q : V → Prop) (L : VS) :=
  ∃ w ∈ U, w.p < v.p ∧ Q w.p ∧ insert v.p L ⊆ w.T ∧ need v.r n ≤ weight w.r

/- A world gives local extension rules. The argument Q imposes the
   restrictions from earlier nodes. L lists current higher labels.
   A new child's T must also allow the parent label. -/
structure World (P : Pool) (b : Graph) (X : VS) (U : NS) : Prop where
  live : ∀ v ∈ U, ∀ y ∈ v.T, y ∈ S → Near P y (fun z => z ∈ v.T)
  endpt : ∀ v ∈ U, Leaf v → v.p ∈ X ∧ ∀ y ∈ v.T, v.p < y → v.p ∉ lower b y
  sp : ∀ v ∈ U, ¬ Leaf v → v.p ∈ S
  grow : ∀ v ∈ U, ¬ Leaf v → ∀ n Q, Near P v.p Q →
    ∀ L : VS, L.Countable → L ⊆ v.T → (∀ y ∈ L, v.p < y) → Legal U v n Q L

def Compat (U C : NS) := C ⊆ U ∧ ∀ v ∈ C, ∀ w ∈ C, v.p < w.p → w.p ∈ v.T
def Pack (U C : NS) := C.Countable ∧ Compat U C
def Request (C : NS) (v : Node) (n : ℕ) (w : Node) :=
  w.p < v.p ∧ (∀ u ∈ C, u.p < v.p → u.p < w.p) ∧ need v.r n ≤ weight w.r
def Sat (U C : NS) := Compat U C ∧ ∀ v ∈ C, ¬ Leaf v → ∀ n,
  ∀ A : NS, A.Countable → A ⊆ C → ∃ w ∈ C, Request A v n w

variable {U C E : NS} {v w : Node}

/- Insert just below v, above every existing label below v. This
   preserves compatibility with both sides of a countable collection. -/
theorem insertOne (sys : System b P) (u : World P b X U) (hc : Pack U C)
    (hv : v ∈ C) (e : ¬ Leaf v) (n : ℕ) :
    ∃ w, Pack U (insert w C) ∧ Request C v n w := by
  have sp := u.sp v (hc.2.1 hv) e
  have := hc.1.to_subtype
  let f (i : C) (x : V) := i.val.p < v.p → i.val.p < x ∧ x ∈ i.val.T
  have a (i : C) : Near P v.p (f i) := by
    by_cases hi : i.val.p < v.p
    · exact (sys.both sp (sys.up hi)
        (u.live i.val (hc.2.1 i.property) _ (hc.2.2 _ i.property _ hv hi) sp)).imp
          (fun _ _ g _ => g)
    · exact (sys.triv sp).imp (fun _ _ _ l => (hi l).elim)
  let L := {y | v.p < y ∧ ∃ i ∈ C, i.p = y}
  have hL : L.Countable := (hc.1.image Node.p).mono (fun _ g => g.2)
  have lt : L ⊆ v.T := by
    rintro _ ⟨l,i,hi,rfl⟩
    exact hc.2.2 _ hv _ hi l
  obtain ⟨w,hw,l,g,m,d⟩ := u.grow v (hc.2.1 hv) e n _ (sys.allNear sp a)
    L hL lt (fun _ h => h.1)
  refine ⟨w,⟨hc.1.insert w,?_,?_⟩,l,fun i hi h => (g ⟨i,hi⟩ h).1,d⟩
  · rintro i (rfl|h)
    · exact hw
    · exact hc.2.1 h
  · intro i hi j hj hij
    rcases hi with rfl|hi
    · rcases hj with rfl|hj
      · exact (lt_irrefl _ hij).elim
      rcases lt_trichotomy j.p v.p with h|h|h
      · exact (hij.not_ge (g ⟨j,hj⟩ h).1.le).elim
      · exact m (Or.inl h)
      · exact m (Or.inr ⟨h,j,hj,rfl⟩)
    · rcases hj with rfl|hj
      · exact (g ⟨i,hi⟩ (hij.trans l)).2
      · exact hc.2.2 i hi j hj hij

theorem compatUnion {I : Type} [LinearOrder I] {f : I → NS}
    (a : ∀ i, Compat U (f i)) (m : ∀ i j, i < j → f i ⊆ f j) :
    Compat U (⋃ i, f i) := by
  refine ⟨Set.iUnion_subset (fun i => (a i).1),?_⟩
  intro v hv w hw l
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hw
  rcases lt_trichotomy i j with h|rfl|h
  · exact (a j).2 _ (m _ _ h hi) _ hj l
  · exact (a i).2 _ hi _ hj l
  · exact (a i).2 _ hi _ (m _ _ h hj) l

def Round (A B : NS) := A ⊆ B ∧ ∀ v ∈ A, ¬ Leaf v → ∀ n, ∃ w ∈ B, Request A v n w

theorem oneRound (sys : System b P) (u : World P b X U) (hc : Pack U C)
    (hne : C.Nonempty) : ∃ E, Pack U E ∧ Round C E := by
  have hn : (C ×ˢ (Set.univ : Set ℕ)).Nonempty := by
    obtain ⟨v,hv⟩ := hne
    exact ⟨(v,0),hv,trivial⟩
  obtain ⟨a,ha⟩ := (hc.1.prod (Set.countable_univ (α := ℕ))).exists_eq_range hn
  let T := {A : NS // Pack U A ∧ C ⊆ A}
  have go (n : ℕ) (A : T) : ∃ B : T, A.val ⊆ B.val ∧
      (¬ Leaf (a n).1 → ∃ w ∈ B.val, Request C (a n).1 (a n).2 w) := by
    by_cases e : Leaf (a n).1
    · exact ⟨A,Set.Subset.rfl,fun h => (h e).elim⟩
    have h : a n ∈ C ×ˢ (Set.univ : Set ℕ) := ha.symm ▸ Set.mem_range_self n
    obtain ⟨w,hw,l,g,d⟩ := insertOne sys u A.property.1 (A.property.2 h.1) e (a n).2
    exact ⟨⟨_,hw,fun _ hi => Or.inr (A.property.2 hi)⟩,fun _ hi => Or.inr hi,
      fun _ => ⟨w,Or.inl rfl,l,fun i h => g i (A.property.2 h),d⟩⟩
  choose step' good using go
  let f : ℕ → T := Nat.rec ⟨C,hc,Set.Subset.rfl⟩ step'
  have sub (i j : ℕ) (h : i ≤ j) : (f i).val ⊆ (f j).val := by
    induction j, h using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact ih.trans (good j (f j)).1
  refine ⟨⋃ i, (f i).val,⟨Set.countable_iUnion (fun i => (f i).property.1.1),
    compatUnion (fun i => (f i).property.1.2) (fun i j l => sub i j l.le)⟩,
    fun _ h => Set.mem_iUnion.mpr ⟨0,h⟩,?_⟩
  intro v hv e n
  obtain ⟨i,hi⟩ := show (v,n) ∈ Set.range a by rw [← ha]; exact ⟨hv,trivial⟩
  have g : ¬ Leaf (a i).1 → ∃ w ∈ (f (i+1)).val, Request C (a i).1 (a i).2 w :=
    (good i (f i)).2
  rw [hi] at g
  obtain ⟨w,hw,r⟩ := g e
  exact ⟨w,Set.mem_iUnion.mpr ⟨i+1,hw⟩,r⟩

/- Each round answers every current request. After K rounds any
   countable family was present together before some later round. -/
theorem saturate (sys : System b P) (u : World P b X U) {root : Node}
    (hr : root ∈ U) : ∃ C, Sat U C ∧ root ∈ C := by
  have start : Pack U {root} := by
    refine ⟨Set.countable_singleton _,?_,?_⟩
    · rintro _ rfl
      exact hr
    · rintro _ rfl _ rfl l
      exact (lt_irrefl _ l).elim
  let T := {A : NS // Pack U A ∧ root ∈ A}
  let past (i : K) (g : {j // j < i} → T) := insert root (⋃ j, (g j).val)
  obtain ⟨f,hf⟩ := recur (fun i : K => fun g (A : T) =>
      Pack U (past i g) → Round (past i g) A.val) (by
    intro i g
    by_cases h : Pack U (past i g)
    · obtain ⟨E,he,r⟩ := oneRound sys u h ⟨root,Or.inl rfl⟩
      exact ⟨⟨E,he,r.1 (Or.inl rfl)⟩,fun _ => r⟩
    · exact ⟨⟨_,start,rfl⟩,fun e => (h e).elim⟩)
  let A (i : K) := past i (fun j => f j.val)
  have prior (i j : K) (l : i < j) : (f i).val ⊆ A j :=
    fun _ e => Or.inr (Set.mem_iUnion.mpr ⟨⟨i,l⟩,e⟩)
  have hrnd (i : K) : Round (A i) (f i).val := by
    induction i using (wellFounded_lt (α := K)).induction with
    | h i ih =>
      apply hf
      have := beforeK i
      let g (j : {j // j < i}) := (f j.val).val
      have c : Compat U (⋃ j, g j) :=
        compatUnion (fun j => (f j.val).property.1.2)
          (fun j k l => (prior _ _ l).trans (ih k.val k.property).1)
      refine ⟨(Set.countable_iUnion (fun j : {j // j < i} =>
        (f j.val).property.1.1)).insert root,?_,?_⟩
      · rintro x (rfl|hx)
        · exact hr
        · exact c.1 hx
      · intro x hx y hy l
        rcases hx with rfl|hx
        · rcases hy with rfl|hy
          · exact (lt_irrefl _ l).elim
          obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
          exact (f j.val).property.1.2.2 _ (f j.val).property.2 _ hj l
        · rcases hy with rfl|hy
          · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
            exact (f j.val).property.1.2.2 _ hj _ (f j.val).property.2 l
          · exact c.2 _ hx _ hy l
  obtain ⟨i,hi⟩ := aboveK ∅ Set.countable_empty
  refine ⟨⋃ j, (f j).val,⟨compatUnion (fun j => (f j).property.1.2)
    (fun j k l => (prior j k l).trans (hrnd k).1),?_⟩,
    Set.mem_iUnion.mpr ⟨i,(f i).property.2⟩⟩
  intro v hv e n E he hE
  have := he.to_subtype
  choose g hg using fun w : E => Set.mem_iUnion.mp (hE w.property)
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hv
  obtain ⟨k,hk⟩ := aboveK _ ((Set.countable_range g).insert j)
  have sub : E ⊆ A k := fun w hw =>
    prior _ k (hk _ (Or.inr (Set.mem_range_self (⟨w,hw⟩ : E)))) (hg ⟨w,hw⟩)
  obtain ⟨w,hw,l,a,d⟩ := (hrnd k).2 v (prior j k (hk _ (Or.inl rfl)) hj) e n
  exact ⟨w,Set.mem_iUnion.mpr ⟨k,hw⟩,l,fun x h => a x (sub h),d⟩

/- A segment starts above the specified earlier nodes. Its right
   endpoint may be included only at a leaf. -/
def leaves (C : NS) : VS := {x | ∃ v ∈ C, Leaf v ∧ v.p = x}
def segment (C : NS) (v : Node) (A : NS) : VS :=
  {x | x ∈ leaves C ∧ x ≤ v.p ∧ (¬ Leaf v → x < v.p) ∧ ∀ i ∈ A, i.p < x}
def Below (C : NS) (v : Node) (A : NS) :=
  A.Countable ∧ A ⊆ C ∧ ∀ i ∈ A, i.p < v.p

/- A block of type at least d past each countable family yields
   an embedding of d times the index ordinal by lexicographic order. -/
theorem highMany (ha : Below C v E)
    (h : ∀ A, Below C v A → ∃ w ∈ C, w.p < v.p ∧ High (segment C w A) d) :
    High (segment C v E) (d * ω_ 1) := by
  let T := {w : Node // w ∈ C ∧ w.p < v.p}
  let A (i : K) (g : {j // j < i} → T) :=
    E ∪ Set.range fun j => (g j).val
  have go (i : K) (g : {j // j < i} → T) :
      ∃ w : T, High (segment C w.val (A i g)) d := by
    have := beforeK i
    have hh : Below C v (A i g) := by
      refine ⟨ha.1.union (Set.countable_range _),?_,?_⟩
      · rintro x (e|⟨j,rfl⟩)
        · exact ha.2.1 e
        · exact (g j).property.1
      · rintro x (e|⟨j,rfl⟩)
        · exact ha.2.2 x e
        · exact (g j).property.2
    obtain ⟨w,hw,l,t⟩ := h _ hh
    exact ⟨⟨w,hw,l⟩,t⟩
  obtain ⟨g,hg⟩ := recur (fun i f (w : T) => High (segment C w.val (A i f)) d) go
  choose f hf mem using fun i => highMap (hg i)
  let F : K × d.ToType → V := fun x => f x.1 x.2
  have ht : High (segment C v E) (Ordinal.type
      (Prod.Lex ((· < ·) : K → K → Prop) ((· < ·) : d.ToType → _ → Prop))) := by
    apply highOf F
    · intro x y e
      cases e with
      | @left i x j y l =>
        exact (mem i x).2.1.trans_lt ((mem j y).2.2.2 (g i).val
          (Or.inr ⟨⟨i,l⟩,rfl⟩))
      | right i l => exact hf i l
    · rintro ⟨i,x⟩
      exact ⟨(mem i x).1,(mem i x).2.1.trans (g i).property.2.le,
        fun _ => (mem i x).2.1.trans_lt (g i).property.2,
        fun _ e => (mem i x).2.2.2 _ (Or.inl e)⟩
  rw [type_prod_lex] at ht
  change High _ ((typeLT d.ToType) * (typeLT (ω_ 1 : O).ToType)) at ht
  rwa [type_toType,type_toType] at ht

theorem weightBlocks {r : Level} (e : r ≠ .fin 0) :
    ∃ a : O, weight r = a * ω_ 1 ∧ ∀ d : O, (∀ n, need r n ≤ d) → a ≤ d := by
  cases r with
  | fin m =>
    cases m with
    | zero => exact (e rfl).elim
    | succ m =>
      refine ⟨ω_ 1 ^ (m : O),?_,fun _ h => h 0⟩
      change (ω_ 1 : O) ^ ((m+1 : ℕ) : O) = _
      rw [Nat.cast_succ, ← Order.succ_eq_add_one, opow_succ]
  | lim =>
    refine ⟨ω_ 1 ^ ω,?_,?_⟩
    · simp only [weight, ← Order.succ_eq_add_one, opow_succ]
    · intro d h
      apply ((Ordinal.isNormal_opow (one_lt_omega0.trans_le (omega0_le_omega 1))).le_iff_forall_le
        isSuccLimit_omega0).mpr
      intro x l
      obtain ⟨n,rfl⟩ := lt_omega0.mp l
      exact h n
  | top =>
    refine ⟨ω_ 1 ^ (ω+1),?_,fun _ h => h 0⟩
    change (ω_ 1 : O) ^ (ω + 2) = _
    rw [← one_add_one_eq_two, ← add_assoc, ← Order.succ_eq_add_one (ω + 1 : O), opow_succ]

/- Use all requests above a common lower bound. One more request
   puts a common upper bound on their countably many labels. Thus a
   single bounded segment achieves the supremum required in weightBlocks. -/
theorem extract (sat : Sat U C) (hv : v ∈ C) (ha : Below C v E) :
    High (segment C v E) (weight v.r) := by
  suffices ∀ p : V, ∀ w ∈ C, w.p = p → ∀ A, Below C w A →
      High (segment C w A) (weight w.r) from this v.p v hv rfl E ha
  intro p
  induction p using (wellFounded_lt (α := V)).induction with
  | h p ih =>
    rintro w hw rfl A a
    by_cases e : Leaf w
    · have t : w.p ∈ segment C w A := ⟨⟨w,hw,e,rfl⟩,le_rfl,fun g => (g e).elim,a.2.2⟩
      unfold Leaf at e
      rw [e,weight,Nat.cast_zero,opow_zero,← type_unit]
      exact highOf (fun _ => w.p) (by intro _ _ h; cases h) (fun _ => t)
    obtain ⟨d,ed,hd⟩ := weightBlocks e
    rw [ed]
    apply highMany a
    intro B g
    choose f hf l m q using fun n => sat.2 w hw e n B g.1 g.2.1
    obtain ⟨t,ht,lt,upper,_⟩ := sat.2 w hw e 0 (Set.range f)
      (Set.countable_range f) (Set.range_subset_iff.mpr hf)
    refine ⟨t,ht,lt,hd _ (fun n => (q n).trans ?_)⟩
    have below : Below C (f n) B := ⟨g.1,g.2.1,fun i h => m n i h (g.2.2 i h)⟩
    apply highMono (ih _ (l n) _ (hf n) rfl _ below)
    intro x hx
    exact ⟨hx.1,hx.2.1.trans (upper _ (Set.mem_range_self n) (l n)).le,
      fun _ => hx.2.1.trans_lt (upper _ (Set.mem_range_self n) (l n)),hx.2.2.2⟩

theorem leavesRed (u : World P b X U) (sat : Sat U C) : bᶜ.IsClique (leaves C) := by
  apply increasingClique
  rintro _ ⟨v,hv,e,rfl⟩ _ ⟨w,hw,_,rfl⟩ l
  have q := (u.endpt v (sat.1.1 hv) e).2 w.p (sat.1.2 v hv w hw l) l
  exact (SimpleGraph.compl_adj _ _ _).mpr ⟨l.ne, fun h => q ⟨l,h⟩⟩

/- Shield means the whole input avoids blue to all vertices in a test.
   Otherwise an ordinary node can tolerate a later label y if it fails
   on the intersection of a mask with the blue neighbours of y. A mask
   contains the input and is specified by labels strictly below y. -/
def Shield (P : Pool) (b : Graph) (X : VS) (y : V) :=
  ∃ A, Basic P y A ∧ ∀ z ∈ A, ∀ x ∈ X, x ∉ lower b z

def Permit (P : Pool) (b : Graph) (F : Pred) (p : V) (X : VS) (y : V) :=
  Shield P b X y ∨ ∃ q, q < y ∧ ∃ A, Mask b q A ∧ X ⊆ A ∧ ¬ F p (A ∩ lower b y)

def finiteNode (P : Pool) (b : Graph) (n : ℕ) (p : V) (Y : VS) : Node :=
  ⟨p,.fin n,{y | p < y ∧ Permit P b (D P b n) p Y y}⟩
def limitNode (P : Pool) (b : Graph) (m : ℕ) (p : V) (Y : VS) : Node :=
  ⟨p,.lim,{y | p < y ∧ (Shield P b Y y ∨ y ∈ boundTest P b p m)}⟩
def rootNode (p : V) : Node := ⟨p,.top,∅⟩

def Nodes (P : Pool) (b : Graph) (X : VS) : NS := {v |
  (∃ n p Y, Y ⊆ X ∧ D P b n p Y ∧ v = finiteNode P b n p Y) ∨
  (∃ m p Y, Y ⊆ X ∧ W P b p Y ∧ v = limitNode P b m p Y) ∨
  (∃ p, H P b p X ∧ v = rootNode p)}

theorem maskAll (b : Graph) (p : V) : Mask b p Set.univ := by
  exact ⟨∅,Set.countable_empty,by simp,by simp⟩

theorem Mask.later {q : V} (h : Mask b p A) (l : p ≤ q) : Mask b q A := by
  obtain ⟨s,c,e,rfl⟩ := h
  exact ⟨s,c,fun x hx => (e _ hx).trans l,rfl⟩

theorem Mask.extend {q : V} (h : Mask b q A) (p : V) :
    Mask b (max p q) (A ∩ lower b p) := by
  obtain ⟨s,c,e,rfl⟩ := h
  refine ⟨insert p s,c.insert _,?_,?_⟩
  · rintro x (rfl|hx)
    · exact le_max_left _ _
    · exact (e x hx).trans (le_max_right _ _)
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨a,g⟩ j (rfl|hj)
      · exact g
      · exact a j hj
    · intro a
      exact ⟨fun j hj => a j (Or.inr hj),a p (Or.inl rfl)⟩

theorem Shield.live (h : Shield P b X y) (sys : System b P) (s : y ∈ S) :
    Near P y (Shield P b X) := by
  obtain ⟨A,a,g⟩ := h
  exact (a.push sys s).imp (fun _ _ e => ⟨A,e,g⟩)

theorem Shield.down (h : Shield P b X y) (a : Y ⊆ X) : Shield P b Y y := by
  obtain ⟨A,e,g⟩ := h
  exact ⟨A,e,fun z hz x hx => g z hz x (a hx)⟩

theorem liveFin (sys : System b P) {n : ℕ} (l : p < y)
    (e : Permit P b (D P b n) p Y y) (s : y ∈ S) :
    Near P y (fun z => z ∈ (finiteNode P b n p Y).T) := by
  apply sys.both s (sys.up l)
  rcases e with h|⟨q,g,A,m,a,f⟩
  · exact (h.live sys s).imp (fun _ _ e => Or.inl e)
  · have t := sys.test (max p q) p (le_max_left _ _) n A (m.later (le_max_right _ _))
    have u := basicOf (max_lt l g) t f
    exact (sys.both s (sys.up g) u.near).imp
      (fun _ _ h => Or.inr ⟨q,h.1,A,m,a,h.2⟩)

theorem liveLim (sys : System b P) {m : ℕ} (l : p < y)
    (e : Shield P b Y y ∨ y ∈ boundTest P b p m) (s : y ∈ S) :
    Near P y (fun z => z ∈ (limitNode P b m p Y).T) := by
  apply sys.both s (sys.up l)
  rcases e with h|h
  · exact (h.live sys s).imp (fun _ _ a => Or.inl a)
  · exact (basicOf l (sys.bound p m) h).near.imp (fun _ _ a => Or.inr a)

theorem permitOf (P : Pool) (b : Graph) (X : VS) (f : ¬ F p (lower b y)) (l : p < y) :
    Permit P b F p X y := by
  refine Or.inr ⟨p,l,Set.univ,maskAll b p,Set.subset_univ _,?_⟩
  rwa [Set.univ_inter]

theorem permitLift (sys : System b P) (sp : p ∈ S) {C : V → Prop} {J : Pred}
    (h : ∀ Z, Pos P p {t | C t ∧ F t Z} → J p Z)
    (e : Permit P b J p X y) :
    Near P p (fun t => C t → Permit P b F t X y) := by
  rcases e with a|⟨q,l,A,m,u,f⟩
  · exact (sys.triv sp).imp fun _ _ _ _ => Or.inl a
  · exact (avoid sp (fun r => f (h _ r))).imp fun _ _ g c =>
      Or.inr ⟨q,l,A,m,u,fun w => g ⟨c,w⟩⟩

theorem permitPass (sys : System b P) (sp : p ∈ S) (l : p < y)
    (e : Permit P b (pass P b F) p X y) :
    Near P p (fun t => Permit P b F t (X ∩ lower b p) y) := by
  rcases e with a|⟨q,r,A,m,u,f⟩
  · exact (sys.triv sp).imp fun _ _ _ => Or.inl (a.down Set.inter_subset_left)
  · unfold pass at f
    refine (avoid sp f).imp ?_
    intro t _ g
    refine Or.inr ⟨max p q,max_lt l r,A ∩ lower b p,m.extend p,
      Set.inter_subset_inter u Set.Subset.rfl,?_⟩
    rw [Set.inter_assoc,Set.inter_comm (lower b p),← Set.inter_assoc]
    exact g

theorem selectMany (sys : System b P) (e : Pos P p X) (h : Near P p Q)
    (hc : Y.Countable) {f : V → V → Prop} (a : ∀ y ∈ Y, Near P p (f y)) :
    ∃ t, t < p ∧ t ∈ X ∧ Q t ∧ ∀ y ∈ Y, f y t := by
  have := hc.to_subtype
  obtain ⟨t,l,g,u,m⟩ := e.pick (sys.both e.1 h
    (sys.allNear e.1 (f := fun i : Y => f i.val) fun i => a _ i.property))
  exact ⟨t,l,g,u,fun y hy => m ⟨y,hy⟩⟩

def Launch (U : NS) (p : V) (Q : V → Prop) (L : VS) (r : Level) :=
  ∃ w ∈ U, w.p < p ∧ Q w.p ∧ insert p L ⊆ w.T ∧ w.r = r

variable {L : VS} {n m : ℕ}

/- A pass is carried out during insertion. The intermediate label is
   retained in the mask used to certify compatibility. -/
theorem launchD (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2))
    (sub : Y ⊆ X) (a : D P b (n+1) p Y) (h : Near P p Q)
    (c : L.Countable) (l : ∀ y ∈ L, p < y)
    (f : ∀ y ∈ L, Permit P b (D P b (n+1)) p Y y) :
    Launch (Nodes P b X) p Q L (.fin n) := by
  let F := D P b n
  rcases a with e|e
  · have g (y) (hy : y ∈ L) :
        Near P p (fun t => ¬ F t (lower b p) → Permit P b F t Y y) :=
      permitLift sys e.1 (C := fun t => ¬ F t (lower b p)) (fun _ u => Or.inl u) (f y hy)
    obtain ⟨t,r,⟨j,k⟩,q,v⟩ := selectMany sys e h c g
    refine ⟨finiteNode P b n t Y, Or.inl ⟨n,t,Y,sub,k,rfl⟩,r,q,?_,rfl⟩
    rintro y (rfl|hy)
    · exact ⟨r,permitOf P b Y j r⟩
    · exact ⟨r.trans (l y hy),v y hy j⟩
  · let J := pass P b F
    have g (y) (hy : y ∈ L) :
        Near P p (fun t => t ∈ lower b p → Permit P b J t Y y) :=
      permitLift sys e.1 (C := fun t => t ∈ lower b p) (fun _ u => Or.inr u) (f y hy)
    obtain ⟨t,r,⟨j,k⟩,q,v⟩ := selectMany sys e (h.push sys e.1) c g
    have lo : ∀ y ∈ insert p L, t < y := by
      rintro y (rfl|hy)
      · exact r
      · exact r.trans (l y hy)
    have pr : ∀ y ∈ insert p L, Permit P b J t Y y := by
      rintro y (rfl|hy)
      · exact permitOf P b Y (passFail sys hb (lawsD sys n) j) r
      · exact v y hy j
    have a' (y) (hy : y ∈ insert p L) :
        Near P t (fun i => Permit P b F i (Y ∩ lower b t) y) :=
      permitPass sys k.1 (lo y hy) (pr y hy)
    obtain ⟨i,d,g',q',u⟩ := selectMany sys k q (c.insert p) a'
    refine ⟨finiteNode P b n i (Y ∩ lower b t),
      Or.inl ⟨n,i,_,Set.inter_subset_left.trans sub,g',rfl⟩,d.trans r,q',?_,rfl⟩
    exact fun y hy => ⟨d.trans (lo y hy),u y hy⟩

/- Choose one sufficiently large successful option before imposing
   countably many restrictions on its child. -/
theorem launchW (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2))
    (sub : Y ⊆ X) (a : W P b p Y) (h : Near P p Q)
    (c : L.Countable) (l : ∀ y ∈ L, p < y)
    (f : L ⊆ (limitNode P b m p Y).T) (n : ℕ) :
    Legal (Nodes P b X) (limitNode P b m p Y) n Q L := by
  obtain ⟨i,e,g⟩ := a (max n m)
  have e1 := (le_max_left _ _).trans e
  have e2 := (le_max_right _ _).trans e
  have pr (y) (hy : y ∈ L) : Permit P b (D P b (i+1)) p Y y := by
    rcases (f hy).2 with w|w
    · exact Or.inl w
    · exact permitOf P b Y (w i e2) (l y hy)
  obtain ⟨w,hw,d,q,u,r⟩ := launchD sys hb sub g h c l pr
  refine ⟨w,hw,d,q,u,?_⟩
  rw [r]
  exact (Ordinal.isNormal_opow (one_lt_omega0.trans_le (omega0_le_omega 1))).monotone
    (Nat.cast_le.mpr e1)

/- At the top a direct child keeps one lower bound on its options.
   A passing child uses a single test shielding its entire input. -/
theorem launchH (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2))
    (a : H P b p X) (h : Near P p Q) :
    Launch (Nodes P b X) p Q ∅ .lim := by
  rcases a with e|e
  · obtain ⟨t,r,⟨j,k⟩,q⟩ := e.pick h
    obtain ⟨m,g⟩ := wFail j
    refine ⟨limitNode P b m t X,Or.inr (Or.inl ⟨m,t,X,Set.Subset.rfl,k,rfl⟩),
      r,q,?_,rfl⟩
    rintro y (rfl|hy)
    · exact ⟨r,Or.inr g⟩
    · exact hy.elim
  · obtain ⟨t,r,⟨j,k⟩,q⟩ := e.pick (h.push sys e.1)
    obtain ⟨A,ha,f⟩ := avoid k.1 (blueSmall sys hb j)
    have safe : p ∈ safeTest b t A :=
      fun x hx a e => f x a.1 hx ⟨a,e⟩
    have ka := (lawsPass sys (lawsW sys)).keep k ha
    obtain ⟨i,d,m,z⟩ := ka.pick q
    let Y := X ∩ A ∩ lower b t
    have shield : Shield P b Y p :=
      ⟨_,basicOf r (sys.safe t A ha.1) safe,fun _ hy _ hx => hy _ hx.1.2 hx.2⟩
    refine ⟨limitNode P b 0 i Y,Or.inr (Or.inl ⟨0,i,Y,fun _ u => u.1.1,m,rfl⟩),
      d.trans r,z,?_,rfl⟩
    rintro y (rfl|hy)
    · exact ⟨d.trans r,Or.inl shield⟩
    · exact hy.elim

theorem stepS (h : step P b F p X) : p ∈ S := h.elim (fun e => e.1) (fun e => e.1)

theorem nodesWorld (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2)) (X : VS) :
    World P b X (Nodes P b X) := by
  constructor
  · rintro _ (⟨n,t,Y,_,_,rfl⟩|⟨m,t,Y,_,_,rfl⟩|⟨t,_,rfl⟩) y e s
    · exact liveFin sys e.1 e.2 s
    · exact liveLim sys e.1 e.2 s
    · exact e.elim
  · rintro _ (⟨n,t,Y,sub,a,rfl⟩|⟨m,t,Y,_,_,rfl⟩|⟨t,_,rfl⟩) e
    · change Level.fin n = Level.fin 0 at e
      cases e
      refine ⟨sub a,?_⟩
      intro y hy _ u
      rcases hy.2 with ⟨A,ha,g⟩|⟨q,l,A,r,sub',f⟩
      · exact g y ha.2 t a u
      · exact f ⟨sub' a,u⟩
    · cases e
    · cases e
  · rintro _ (⟨n,t,Y,_,a,rfl⟩|⟨m,t,Y,_,a,rfl⟩|⟨t,a,rfl⟩) e
    · cases n with
      | zero => exact (e rfl).elim
      | succ n => exact stepS a
    · obtain ⟨i,_,g⟩ := a 0
      exact stepS g
    · exact stepS a
  · rintro _ (⟨n,t,Y,sub,a,rfl⟩|⟨m,t,Y,sub,a,rfl⟩|⟨t,a,rfl⟩) e i Q h L c f l
    · cases n with
      | zero => exact (e rfl).elim
      | succ n =>
        obtain ⟨w,hw,r,q,g,j⟩ := launchD sys hb sub a h c l (fun _ hy => (f hy).2)
        refine ⟨w,hw,r,q,g,?_⟩
        rw [j]
        exact le_rfl
    · exact launchW sys hb sub a h c l f i
    · obtain ⟨w,hw,r,q,g,j⟩ := launchH sys hb a h
      refine ⟨w,hw,r,q,?_,?_⟩
      · rintro y (rfl|hy)
        · exact g (Or.inl rfl)
        · exact (f hy).elim
      · rw [j]
        exact le_rfl

noncomputable abbrev theta : O := ω_ 1 ^ (ω + 2)

theorem realizeH (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2)) (a : H P b p X) :
    ∃ s, bᶜ.IsClique s ∧ High s theta ∧ s ⊆ X ∩ lower bᶜ p := by
  have u := nodesWorld sys hb X
  have hroot : rootNode p ∈ Nodes P b X := Or.inr (Or.inr ⟨p,a,rfl⟩)
  obtain ⟨C,sat,hr⟩ := saturate sys u hroot
  have g := extract sat hr (E := ∅) ⟨Set.countable_empty,Set.empty_subset _,by simp⟩
  refine ⟨segment C (rootNode p) ∅, (SimpleGraph.isClique_iff _).mpr
    (((SimpleGraph.isClique_iff _).mp (leavesRed u sat)).mono fun _ h => h.1),g,?_⟩
  intro x hx
  have l : x < p := hx.2.2.1 (by intro e; cases e)
  obtain ⟨v,hv,f,rfl⟩ := hx.1
  obtain ⟨m,q⟩ := u.endpt v (sat.1.1 hv) f
  have e := q p (sat.1.2 v hv _ hr l) l
  exact ⟨m,l,(SimpleGraph.compl_adj _ _ _).mpr ⟨l.ne,fun h => e ⟨l,h⟩⟩⟩

theorem smallPlus {a d : O} (ha : a.card ≤ k) (hd : d.card ≤ k) :
    (a+d).card ≤ k := by
  rw [Ordinal.card_add]
  exact (add_le_add ha hd).trans (add_eq_self k0).le

theorem twoSmall : (2 : O).card ≤ k := by
  rw [← one_add_one_eq_two]
  exact smallPlus (Ordinal.card_one.le.trans k1) (Ordinal.card_one.le.trans k1)

theorem kSmall : (ω_ 1 : O).card ≤ k := (Ordinal.card_omega _).le

theorem thetaSmall : theta.card ≤ k :=
  (Ordinal.card_opow_le _ _).trans (max_le k0 (max_le kSmall
    (smallPlus (Ordinal.card_omega0.le.trans k0) twoSmall)))

/- For a red pair the lower root must succeed on the blue
   neighbourhood of the higher vertex. Otherwise we could append
   the pair to the clique obtained from the red neighbourhood. -/
theorem forceBlue (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2)) (hr : ¬ Hit bᶜ (theta + 2))
    (a : H P b p Set.univ) (l : p ∈ lower bᶜ y) : H P b p (lower b y) := by
  have split : H P b p (lower bᶜ y) ∨ H P b p (lower b y) := by
    apply (lawsH sys).split a
    intro x e _
    have g := e.trans_lt l.1
    by_cases u : b.Adj x y
    · exact Or.inr ⟨g,u⟩
    · exact Or.inl ⟨g,(SimpleGraph.compl_adj _ _ _).mpr ⟨g.ne,u⟩⟩
  apply split.resolve_left
  intro h
  obtain ⟨s,c,d,g⟩ := realizeH sys hb h
  exact hr (appendTwo c d (fun _ hx => ⟨(g hx).2,(g hx).1⟩) l.1 l.2)

theorem redPair (tb : Thin b) (g : ¬ Small X) :
    ∃ y ∈ X, ∃ z ∈ X, y < z ∧ bᶜ.Adj y z := by
  by_contra e
  apply g
  apply tb
  apply increasingClique
  intro y hy z hz l
  by_contra h
  exact e ⟨y,hy,z,hz,l,(SimpleGraph.compl_adj _ _ _).mpr ⟨l.ne,h⟩⟩

/- Obtain two higher blue neighbours forming a red pair. Transfer
   their two avoidance tests to a slightly lower available root. -/
theorem finalPair (sys : System b P) (hb : ¬ Hit b (ω_ 1 + 2)) (hr : ¬ Hit bᶜ (theta + 2)) :
    False := by
  have tr := thinOf hr (smallPlus thetaSmall twoSmall)
  have tb := thinOf hb (smallPlus kSmall twoSmall)
  let T := {p ∈ S | H P b p Set.univ}
  have a : Big T := available sys tr
  have ref : Big {p ∈ T | Pos P p (T ∩ lower bᶜ p)} :=
    reflectBig sys (by rw [compl_compl]; exact tb) a (fun _ h => h.1)
  obtain ⟨p,⟨hp,pos⟩,many⟩ := rich tr ref (fun _ h => h.1.1)
  obtain ⟨y,ey,z,ez,l,g⟩ := redPair tb many
  obtain ⟨A,ha,f⟩ := avoid hp.1 (blueSmall sys hb ey)
  obtain ⟨B,hb',j⟩ := avoid hp.1 (blueSmall sys hb ez)
  obtain ⟨t,r,⟨ht,m⟩,u,w⟩ :=
    pos.pick (sys.both hp.1 (ha.push sys hp.1) (hb'.push sys hp.1))
  have o := lawsH sys
  have h := o.keep (o.keep (forceBlue sys hb hr ht.2 m) u) w
  obtain ⟨s,c,d,q⟩ := realizeH sys hb h
  apply hr
  apply appendTwo c d _ l g
  intro x hx
  obtain ⟨⟨⟨b₁,xa⟩,xb⟩,_⟩ := q hx
  have xy := b₁.1.trans ey.1
  have xz := b₁.1.trans ez.1
  exact ⟨⟨xy,(SimpleGraph.compl_adj _ _ _).mpr
    ⟨xy.ne,fun e => f x b₁.1 xa ⟨b₁,xy,e⟩⟩⟩,
    xz,(SimpleGraph.compl_adj _ _ _).mpr ⟨xz.ne,fun e => j x b₁.1 xb ⟨b₁,xz,e⟩⟩⟩

theorem conj3 (h : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := by
  intro red blue hc
  rw [← hc.symm.compl_eq]
  obtain ⟨P,sys⟩ := setup h blue
  by_cases hb : Hit blue (ω_ 1 + 2)
  · exact Or.inr hb
  left
  by_contra hr
  exact finalPair sys hb hr

end OMA.S_erdos_1172

theorem OMA.solution : OMA.R_erdos_1172_R1.H3 := OMA.S_erdos_1172.conj3
