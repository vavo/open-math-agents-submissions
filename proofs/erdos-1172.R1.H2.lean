import OMAReductions.R_erdos_1172_R1

-- Relation 2 from @avivorly’s merged proof of erdos-1172 (Left to Solve receipt 90610).
namespace OMA.S_erdos_1172
open Cardinal Ordinal

namespace Second
noncomputable section

-- L, K and D carry the orders of the first three uncountable initial ordinals.
abbrev L := (ω_ 1 : Ordinal.{0}).ToType
abbrev K := (ω_ 2 : Ordinal.{0}).ToType
abbrev D := (ω_ 3 : Ordinal.{0}).ToType
abbrev ell : Cardinal.{0} := ℵ_ 1
abbrev kap : Cardinal.{0} := ℵ_ 2
abbrev del : Cardinal.{0} := ℵ_ 3

theorem s1 : (1 : Ordinal.{0}) = Order.succ 0 := by
  rw [Order.succ_eq_add_one]
  norm_num

theorem s2 : (2 : Ordinal.{0}) = Order.succ 1 := by
  rw [Order.succ_eq_add_one]
  norm_num

theorem s3 : (3 : Ordinal.{0}) = Order.succ 2 := by
  rw [Order.succ_eq_add_one]
  norm_num

theorem sk : kap = Order.succ ell := by
  unfold kap ell
  rw [s2, succ_aleph, Order.succ_eq_add_one]

theorem sd : del = Order.succ kap := by
  unfold del kap
  rw [s3, succ_aleph, Order.succ_eq_add_one]

theorem nk : ℵ₀ ≤ kap := aleph0_le_aleph _
theorem nl : ℵ₀ ≤ ell := aleph0_le_aleph _
theorem lk : ell < kap := sk.symm ▸ Order.lt_succ ell
theorem kd : kap < del := sd.symm ▸ Order.lt_succ kap

theorem sizeL : #L = ell := (mk_toType _).trans (card_omega _)
theorem sizeK : #K = kap := (mk_toType _).trans (card_omega _)
theorem sizeD : #D = del := (mk_toType _).trans (card_omega _)

theorem hasL : Nonempty L :=
  mk_ne_zero_iff.mp (by rw [sizeL]; exact (aleph0_pos.trans_le nl).ne')

theorem hasD : Nonempty D :=
  mk_ne_zero_iff.mp (by rw [sizeD]; exact (aleph0_pos.trans_le (aleph0_le_aleph _)).ne')

theorem segD (x : D) : #(Set.Iio x) ≤ kap := by
  have h := Cardinal.lt_ord.mp ((typein_lt_self x).trans_le (ord_aleph _).ge)
  rw [card_typein] at h
  exact Order.lt_succ_iff.mp (show #(Set.Iio x) < Order.succ kap by rw [← sd]; exact h)

theorem segK (x : K) : #(Set.Iio x) ≤ ell := by
  have h := Cardinal.lt_ord.mp ((typein_lt_self x).trans_le (ord_aleph _).ge)
  rw [card_typein] at h
  exact Order.lt_succ_iff.mp (show #(Set.Iio x) < Order.succ ell by rw [← sk]; exact h)

theorem segL (x : L) : #(Set.Iio x) ≤ ell := (mk_set_le _).trans sizeL.le

theorem boundReg {A I : Type} [LinearOrder A] (f : I → A)
    (h : #I < Order.cof A) : ∃ y, ∀ i, f i < y := by
  have hn : ¬ IsCofinal (Set.range f) :=
    fun hc => h.not_ge ((Order.cof_le hc).trans mk_range_le)
  obtain ⟨y, hy⟩ := not_isCofinal_iff.mp hn
  exact ⟨y, fun i => hy _ (Set.mem_range_self i)⟩

theorem boundD {I : Type} (h : #I ≤ kap) (f : I → D) : ∃ y, ∀ i, f i < y := by
  have hr : del.IsRegular := by rw [sd]; exact isRegular_succ nk
  apply boundReg
  rw [← cof_type, type_toType, ← ord_aleph, hr.cof_ord]
  exact h.trans_lt kd

theorem boundK {I : Type} (h : #I ≤ ell) (f : I → K) : ∃ y, ∀ i, f i < y := by
  have hr : kap.IsRegular := by rw [sk]; exact isRegular_succ nl
  apply boundReg
  rw [← cof_type, type_toType, ← ord_aleph, hr.cof_ord]
  exact h.trans_lt lk

theorem ch (h : GCH) : (2 : Cardinal.{0}) ^ ℵ₀ = ell := by
  rw [← aleph_zero, h, ← s1]

theorem gch (h : GCH) : (2 : Cardinal.{0}) ^ ell = kap := by
  unfold kap ell
  rw [h, ← s2]

-- The only uses of GCH are to count paths and bounded test codes.
theorem paths (h : GCH) : #(ℕ → L) ≤ ell := by
  rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat, sizeL,
    ← ch h, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]

-- A list of parameters indexed by L and the two truth sets on the indices.
abbrev Code (b : D) := (L → Set.Iio b) × Set L × Set L

theorem codes (h : GCH) (b : D) : #(Code b) ≤ kap := by
  have hp : #(L → Set.Iio b) ≤ kap := by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, sizeL]
    refine (Cardinal.power_le_power_right (segD b)).trans ?_
    rw [← gch h, ← Cardinal.power_mul, Cardinal.mul_eq_self nl]
  have hs : #(Set L) = kap := by rw [mk_set, sizeL, gch h]
  unfold Code
  rw [mk_prod, mk_prod, hs]
  simp only [Cardinal.lift_id, Cardinal.mul_eq_self nk]
  exact (mul_le_mul' hp (le_refl kap)).trans (Cardinal.mul_eq_self nk).le

theorem smallUnion {X Y : Set D} (hx : #X ≤ ell) (hy : #Y ≤ ell) : #↥(X ∪ Y) ≤ ell :=
  (mk_union_le X Y).trans ((add_le_add hx hy).trans (Cardinal.add_eq_self nl).le)

theorem smallOne (x : D) : #({x} : Set D) ≤ ell := by
  rw [mk_singleton]
  exact one_le_aleph0.trans nl

theorem smallEmpty : #(∅ : Set D) ≤ ell :=
  (mk_le_mk_of_subset (Set.empty_subset _)).trans (smallOne (Classical.choice hasD))

theorem smallAll {I : Type} (h : #I ≤ ell) (U : I → Set D) (hu : ∀ i, #(U i) ≤ ell) :
    #↥(⋃ i, U i) ≤ ell :=
  (mk_iUnion_le U).trans ((mul_le_mul' h (ciSup_le' hu)).trans (Cardinal.mul_eq_self nl).le)

-- We read colours on increasing pairs only. The opposite colour can use negation
-- since the strict inequalities ensure distinct endpoints.
abbrev Rel := D → D → Prop
def opp (C : Rel) : Rel := fun x y => ¬ C x y

def SeqIn {I : Type} [LT I] (C : Rel) (X : Set D) (f : I → D) : Prop :=
  (∀ i, f i ∈ X) ∧ ∀ i j, i < j → f i < f j ∧ C (f i) (f j)

-- Recursion in a fixed set. At stage i the range of the previous values is small.
theorem grow {I : Type} [LinearOrder I] [WellFoundedLT I]
    {c : Cardinal.{0}} {C : Rel} {X : Set D} (hi : ∀ i : I, #(Set.Iio i) ≤ c)
    (step : ∀ U : Set D, U ⊆ X → #U ≤ c → ∃ y ∈ X, ∀ x ∈ U, x < y ∧ C x y) :
    ∃ f : I → D, SeqIn C X f := by
  have H (i : I) (g : ∀ j, j < i → X) :
      ∃ y : X, ∀ j (h : j < i), (g j h).val < y.val ∧ C (g j h).val y.val := by
    let u : Set.Iio i → D := fun j => (g j.val j.property).val
    have us : Set.range u ⊆ X := by
      rintro _ ⟨j, rfl⟩
      exact (g j.val j.property).property
    obtain ⟨y, hy, hh⟩ := step _ us (mk_range_le.trans (hi i))
    exact ⟨⟨y, hy⟩, fun j h => hh _ (Set.mem_range_self (f := u) ⟨j, h⟩)⟩
  let F := fun i g => Classical.choose (H i g)
  let f : I → X := wellFounded_lt.fix (C := fun _ => X) F
  refine ⟨fun i => (f i).val, fun i => (f i).property, ?_⟩
  intro i j hij
  have e : f j = F j (fun i _ => f i) := WellFounded.fix_eq _ _ _
  change (f i).val < (f j).val ∧ C (f i).val (f j).val
  rw [e]
  exact Classical.choose_spec (H j (fun i _ => f i)) i hij

def NoLong (C : Rel) : Prop := ∀ f : D → D, SeqIn C Set.univ f → False

def Avoid (C : Rel) (I : Type) [LT I] : Prop :=
  ∀ (f : K → D) (g : I → D), SeqIn C Set.univ f → SeqIn C Set.univ g →
    (∀ i j, f i < g j ∧ C (f i) (g j)) → False

theorem SeqIn.all {I : Type} [LT I] {C : Rel} {X : Set D} {f : I → D}
    (hf : SeqIn C X f) : SeqIn C Set.univ f := ⟨fun _ => trivial, hf.2⟩

-- Rich gives strict bounds below a for all small sets of parameters.
-- ClosedAt will be applied to functions bounding the bad points for each code.
def Rich (a : D) : Prop :=
  ∀ U : Set D, U ⊆ Set.Iio a → #U ≤ ell → ∃ b < a, ∀ u ∈ U, u < b

def ClosedAt (F : D → D) (a : D) : Prop := ∀ b, b < a → F b < a

-- Each new value dominates F on the initial segments below all earlier values.
-- Take the least strict upper bound of the resulting K-sequence.
theorem diagonal (F : D → D) : ∃ a, Rich a ∧ ClosedAt F a := by
  have hm (x : D) : ∃ z, ∀ b, b < x → F b < z := by
    obtain ⟨z, hz⟩ := boundD (segD x) (fun i => F i.val)
    exact ⟨z, fun b hb => hz ⟨b, hb⟩⟩
  choose m hM using hm
  let R : Rel := fun x y => m x < y
  have step (U : Set D) (_ : U ⊆ Set.univ) (hu : #U ≤ ell) :
      ∃ y ∈ (Set.univ : Set D), ∀ x ∈ U, x < y ∧ R x y := by
    obtain ⟨y, hy⟩ := boundD (hu.trans lk.le) (fun i => max i.val (m i.val))
    exact ⟨y, trivial, fun x hx => max_lt_iff.mp (hy ⟨x, hx⟩)⟩
  obtain ⟨f, hf⟩ := grow segK step
  let S : Set D := {a | ∀ i, f i < a}
  obtain ⟨u, hu⟩ := boundD sizeK.le f
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min S ⟨u, hu⟩
  change ∀ i, f i < a at ha
  have co (b : D) (hb : b < a) : ∃ i, b < f i := by
    have hn : ¬ ∀ i, f i < b := fun h => hmin b h hb
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hn
    obtain ⟨j, hj⟩ := boundK (mk_nat.le.trans nl) (fun _ : ℕ => i)
    exact ⟨j, (le_of_not_gt hi).trans_lt (hf.2 i j (hj 0)).1⟩
  refine ⟨a, ?_, ?_⟩
  · intro U hs hc
    have hU (x : U) : ∃ i, x.val < f i := co _ (hs x.property)
    choose g hg using hU
    obtain ⟨j, hj⟩ := boundK hc g
    refine ⟨f j, ha j, ?_⟩
    intro x hx
    exact (hg ⟨x,hx⟩).trans (hf.2 _ _ (hj ⟨x,hx⟩)).1
  · intro b hb
    obtain ⟨i, hi⟩ := co b hb
    obtain ⟨j, hj⟩ := co _ (ha i)
    have hij : i < j := (show StrictMono f from fun _ _ h => (hf.2 _ _ h).1).lt_iff_lt.mp hj
    exact (hM _ _ hi).trans (lt_trans (hf.2 i j hij).2 (ha j))

theorem monoBound {C : Rel} (hn : NoLong C) (X : Set D)
    (hx : ∀ x ∈ X, ∀ y ∈ X, x < y → C x y) : ∃ b, ∀ x ∈ X, x < b := by
  by_contra h
  have step (U : Set D) (hu : U ⊆ X) (hm : #U ≤ kap) :
      ∃ y ∈ X, ∀ x ∈ U, x < y ∧ C x y := by
    obtain ⟨b, hb⟩ := boundD hm (fun x => x.val)
    have hh : ¬ ∀ x ∈ X, x < b := fun t => h ⟨b, t⟩
    obtain ⟨y, hy⟩ := Classical.not_forall.mp hh
    obtain ⟨hyx, hby⟩ := Classical.not_imp.mp hy
    have g (x : D) (hux : x ∈ U) : x < y :=
      (hb ⟨x,hux⟩).trans_le (le_of_not_gt hby)
    exact ⟨y, hyx, fun x ht => ⟨g x ht, hx x (hu ht) y hyx (g x ht)⟩⟩
  obtain ⟨f, hf⟩ := grow segD step
  exact hn f hf.all

-- A trial point x passes the tests at z if it lies above z and agrees with a
-- on the colour and an auxiliary predicate. Taking E = C tests just the colour.
def MatchAt (C E : Rel) (a x z : D) : Prop :=
  z < x ∧ (C z x ↔ C z a) ∧ (E z x ↔ E z a)

def Pos (C E : Rel) (a : D) (X : Set D) : Prop :=
  ∀ U : Set D, U ⊆ Set.Iio a → #U ≤ ell →
    ∃ x ∈ X, x < a ∧ ∀ z ∈ U, MatchAt C E a x z

def Fits (C E : Rel) {b : D} (p : Code b) (x : D) : Prop :=
  ∀ i, (p.1 i).val < x ∧ (C (p.1 i).val x ↔ i ∈ p.2.1) ∧
    (E (p.1 i).val x ↔ i ∈ p.2.2)

-- For a fixed code, points fitting it with no earlier red witness in Y
-- form a blue set. Bound them for all codes below b, then close under that bound.
theorem reflectPos {C : Rel} (h : GCH) (hn : NoLong (opp C)) (E : Rel) (Y : Set D) :
    ∃ F, ∀ a, Rich a → ClosedAt F a → a ∈ Y →
      Pos C E a {x | x ∈ Y ∧ C x a} := by
  let Bad (b : D) (p : Code b) : Set D := {x | x ∈ Y ∧ Fits C E p x ∧
    ¬ ∃ y ∈ Y, y < x ∧ Fits C E p y ∧ C y x}
  have bnd (b : D) (p : Code b) : ∃ d, ∀ x ∈ Bad b p, x < d := by
    apply monoBound hn
    intro x hx y hy hxy he
    exact hy.2.2 ⟨x, hx.1, hxy, hx.2.1, he⟩
  choose d hd using bnd
  have bf (b : D) : ∃ z, ∀ p, d b p < z := boundD (codes h b) (d b)
  choose F hF using bf
  refine ⟨F, ?_⟩
  intro a hr hc hy U hu hm
  obtain ⟨v, hv, _⟩ := hr ∅ (Set.empty_subset _) smallEmpty
  let V := U ∪ {v}
  have vs : V ⊆ Set.Iio a := Set.union_subset hu (Set.singleton_subset_iff.mpr hv)
  have vm : #V ≤ ell := smallUnion hm (smallOne v)
  obtain ⟨b, hb, hbb⟩ := hr V vs vm
  have : Nonempty V := ⟨⟨v, Or.inr rfl⟩⟩
  obtain ⟨e⟩ := (Cardinal.le_def V L).mp (vm.trans sizeL.ge)
  let g : L → V := Function.invFun e
  have hg : Function.Surjective g := Function.invFun_surjective e.injective
  let q : L → Set.Iio b := fun i => ⟨(g i).val, hbb _ (g i).property⟩
  let p : Code b := (q, {i | C (q i).val a}, {i | E (q i).val a})
  have ha : Fits C E p a := fun i => ⟨lt_trans (q i).property hb, Iff.rfl, Iff.rfl⟩
  have hex : ∃ y ∈ Y, y < a ∧ Fits C E p y ∧ C y a := by
    by_contra hf
    exact (hc b hb).not_ge ((hd b p a ⟨hy, ha, hf⟩).trans (hF b p)).le
  obtain ⟨y, hyY, hya, hfit, hred⟩ := hex
  refine ⟨y, ⟨hyY, hred⟩, hya, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := hg ⟨z, Or.inl hz⟩
  have hzq : (q i).val = z := congrArg Subtype.val hi
  rw [← hzq]
  exact hfit i

theorem posPoint {C E : Rel} {a : D} {X : Set D} (hp : Pos C E a X) :
    ∃ x ∈ X, x < a := by
  obtain ⟨x, hx, ha, _⟩ := hp ∅ (Set.empty_subset _) smallEmpty
  exact ⟨x, hx, ha⟩

-- Combine the witnesses of failure into one small set of tests.
theorem posThin {C E : Rel} {a : D} {X : Set D} (hp : Pos C E a X)
    {I : Type} (hi : #I ≤ ell) (Y : I → Set D) (hn : ∀ i, ¬ Pos C E a (Y i)) :
    Pos C E a {x | x ∈ X ∧ ∀ i, x ∉ Y i} := by
  have h (i : I) : ∃ V : Set D, V ⊆ Set.Iio a ∧ #V ≤ ell ∧
      ¬ ∃ x ∈ Y i, x < a ∧ ∀ z ∈ V, MatchAt C E a x z := by
    obtain ⟨V, hv⟩ := Classical.not_forall.mp (hn i)
    obtain ⟨hs, hv⟩ := Classical.not_imp.mp hv
    exact ⟨V, hs, Classical.not_imp.mp hv⟩
  choose V hs hm hf using h
  intro U hu hc
  have hx : (⋃ i, V i) ⊆ Set.Iio a := Set.iUnion_subset hs
  obtain ⟨x, hxx, hxa, hv⟩ :=
    hp _ (Set.union_subset hu hx) (smallUnion hc (smallAll hi V hm))
  refine ⟨x, ⟨hxx, ?_⟩, hxa, fun z hz => hv z (Or.inl hz)⟩
  intro i hxy
  exact hf i ⟨x, hxy, hxa, fun z hz => hv z (Or.inr (Set.mem_iUnion.mpr ⟨i,hz⟩))⟩

def Cover (P : Set D → Prop) : Prop :=
  ∀ {X : Set D}, P X → ∀ {I : Type}, #I ≤ ell → ∀ Y : I → Set D,
    (∀ x ∈ X, ∃ i, x ∈ Y i) → ∃ i, P (Y i)

theorem posCover (C E : Rel) (a : D) : Cover (Pos C E a) := by
  intro X hp I hi Y hy
  by_contra hn
  obtain ⟨x, hx, _⟩ := posPoint (posThin hp hi Y (not_exists.mp hn))
  obtain ⟨i, hxy⟩ := hy x hx.1
  exact hx.2 i hxy

theorem posOne {C E : Rel} {a t : D} {X : Set D} (hp : Pos C E a X) (ht : t < a) :
    Pos C E a {x | x ∈ X ∧ MatchAt C E a x t} := by
  intro U hu hc
  have hs : ({t} : Set D) ⊆ Set.Iio a := Set.singleton_subset_iff.mpr ht
  obtain ⟨x, hx, ha, hh⟩ := hp _ (Set.union_subset hu hs) (smallUnion hc (smallOne t))
  exact ⟨x, ⟨hx, hh t (Or.inr rfl)⟩, ha, fun z hz => hh z (Or.inl hz)⟩

-- Matching the tests for all previously chosen points enforces every new edge.
theorem posSeq {C E R : Rel} {a : D} {X : Set D} (hp : Pos C E a X)
    (hR : ∀ x ∈ X, ∀ y, MatchAt C E a y x → R x y)
    {I : Type} [LinearOrder I] [WellFoundedLT I] (hi : ∀ i : I, #(Set.Iio i) ≤ ell) :
    ∃ f : I → D, SeqIn R {x | x ∈ X ∧ x < a} f := by
  apply grow hi
  intro U hu hc
  obtain ⟨x, hx, ha, hm⟩ := hp U (fun _ hz => (hu hz).2) hc
  exact ⟨x, ⟨hx, ha⟩, fun z hz => ⟨(hm z hz).1, hR z (hu hz).1 x (hm z hz)⟩⟩

-- At t we need only the basic tests. At the outer point a we include Extra,
-- recording failure of inner positivity for the red-to-t, blue-to-y intersection.
def T (C : Rel) : Set D := {t | Pos C C t {x | C x t}}

def Extra (C : Rel) : Rel := fun t y => ¬ Pos C C t {x | C x t ∧ ¬ C x y}

def Inner (C : Rel) (a t : D) (X : Set D) : Set D := {x | x ∈ X ∧ C x t ∧ ¬ C x a}

def J (C : Rel) (a : D) (X : Set D) : Prop :=
  Pos C (Extra C) a {t | Pos C C t (Inner C a t X)}

theorem anchors {C : Rel} (h : GCH) (hn : NoLong (opp C)) :
    ∃ a, Rich a ∧ Pos C (Extra C) a {t | t ∈ T C ∧ C t a} := by
  obtain ⟨F, hf⟩ := reflectPos h hn C Set.univ
  obtain ⟨G, hg⟩ := reflectPos h hn (Extra C) (T C)
  obtain ⟨a, hr, hc⟩ := diagonal (fun b => max (F b) (G b))
  have hfa : ClosedAt F a := fun b hb => (max_lt_iff.mp (hc b hb)).1
  have hga : ClosedAt G a := fun b hb => (max_lt_iff.mp (hc b hb)).2
  have ht : a ∈ T C := by
    intro U hu hm
    obtain ⟨x, hx, hh⟩ := hf a hr hfa trivial U hu hm
    exact ⟨x, hx.2, hh⟩
  exact ⟨a, hr, hg a hr hga ht⟩

-- If J fails, use Extra to build a red L-tail, then discard all its blue
-- neighbourhoods at once from the positive set of red predecessors of t.
theorem joint {C : Rel} (h : GCH) (hn : NoLong (opp C)) (ha : Avoid C L) :
    ∃ a, Rich a ∧ J C a Set.univ := by
  obtain ⟨a, hr, hp⟩ := anchors h hn
  refine ⟨a, hr, ?_⟩
  by_contra hj
  let Y := {t | Pos C C t (Inner C a t Set.univ)}
  obtain ⟨t, ht, hta⟩ :=
    posPoint (posThin hp (mk_nat.le.trans nl) (fun _ => Y) (fun _ => hj))
  have he : Extra C t a := by
    intro hpos
    apply ht.2 0
    intro U hu hm
    obtain ⟨x, hx, hh⟩ := hpos U hu hm
    exact ⟨x, ⟨trivial, hx⟩, hh⟩
  obtain ⟨g, hg⟩ := posSeq (R := C) (posOne hp hta)
    (fun _ hx _ hm => hm.2.1.mpr hx.1.2) segL
  have htg (i : L) : t < g i := (hg.1 i).1.2.1
  have heg (i : L) : Extra C t (g i) := (hg.1 i).1.2.2.2.mpr he
  let Z (i : L) : Set D := {x | C x t ∧ ¬ C x (g i)}
  have pt : Pos C C t {x | C x t} := ht.1.1
  have pq := posThin pt sizeL.le Z heg
  obtain ⟨f, hf⟩ := posSeq (R := C) pq (fun _ hx _ hm => hm.2.1.mpr hx.1) segK
  apply ha f g hf.all hg.all
  intro i j
  refine ⟨lt_trans (hf.1 i).2 (htg j), ?_⟩
  by_contra hx
  exact (hf.1 i).1.2 j ⟨(hf.1 i).1.1, hx⟩

theorem jointCover (C : Rel) (a : D) : Cover (J C a) := by
  intro X hp I hi Y hy
  apply posCover C (Extra C) a hp hi (fun i => {t | Pos C C t (Inner C a t (Y i))})
  intro t ht
  apply posCover C C t ht hi (fun i => Inner C a t (Y i))
  intro x hx
  obtain ⟨i, hi'⟩ := hy x hx.1
  exact ⟨i, hi', hx.2⟩

-- One contributing t gives red. For blue, choose t above the given parameters
-- and use transitivity of agreement to descend through t.
theorem jointSeq {C : Rel} {a : D} {X : Set D} (hr : Rich a) (hp : J C a X) :
    (∃ f : K → D, SeqIn C {x | x ∈ X ∧ x < a} f) ∧
    (∃ g : K → D, SeqIn (opp C) {x | x ∈ X ∧ x < a} g) := by
  constructor
  · obtain ⟨t, ht, hta⟩ := posPoint hp
    obtain ⟨f, hf⟩ := posSeq (R := C) ht (fun _ hx _ hm => hm.2.1.mpr hx.2.1) segK
    exact ⟨f, fun i => ⟨(hf.1 i).1.1, lt_trans (hf.1 i).2 hta⟩, hf.2⟩
  · have blue : Pos C C a {x | x ∈ X ∧ ¬ C x a} := by
      intro U hu hm
      obtain ⟨b, hb, hbu⟩ := hr U hu hm
      obtain ⟨t, ht, hta, hmt⟩ := posOne hp hb U hu hm
      have hs : U ⊆ Set.Iio t := fun z hz => lt_trans (hbu z hz) ht.2.1
      obtain ⟨x, hx, hxt, hmx⟩ := ht.1 U hs hm
      refine ⟨x, ⟨hx.1, hx.2.2⟩, hxt.trans hta, ?_⟩
      intro z hz
      have eq := (hmx z hz).2.1.trans (hmt z hz).2.1
      exact ⟨(hmx z hz).1, eq, eq⟩
    obtain ⟨g, hg⟩ := posSeq (R := opp C) blue
      (fun _ hx _ hm he => hx.2 (hm.2.1.mp he)) segK
    exact ⟨g, fun i => ⟨(hg.1 i).1.1, (hg.1 i).2⟩, hg.2⟩

def Unb (X : Set D) : Prop := ∀ b, ∃ x ∈ X, b < x

theorem nextD (b : D) : ∃ x, b < x := by
  obtain ⟨x, hx⟩ := boundD (mk_nat.le.trans nk) (fun _ : ℕ => b)
  exact ⟨x, hx 0⟩

theorem tailUnb (b : D) : Unb {x | b < x} := by
  intro z
  obtain ⟨x, hx⟩ := nextD (max b z)
  exact ⟨x, max_lt_iff.mp hx⟩

theorem pickSeq {I : Type} [LinearOrder I] [WellFoundedLT I] {X : Set D}
    (hi : ∀ i : I, #(Set.Iio i) ≤ kap) (hx : Unb X) :
    ∃ f : I → D, (∀ i, f i ∈ X) ∧ StrictMono f := by
  have step (U : Set D) (_ : U ⊆ X) (hm : #U ≤ kap) :
      ∃ y ∈ X, ∀ x ∈ U, x < y ∧ True := by
    obtain ⟨b, hb⟩ := boundD hm (fun x => x.val)
    obtain ⟨y, hy, hby⟩ := hx b
    exact ⟨y, hy, fun x ht => ⟨(hb ⟨x,ht⟩).trans hby, trivial⟩⟩
  obtain ⟨f, hf⟩ := grow (C := fun _ _ => True) hi step
  exact ⟨f, hf.1, fun _ _ h => (hf.2 _ _ h).1⟩

theorem noLong {C : Rel} {I : Type} [LinearOrder I] [WellFoundedLT I]
    (hi : #I ≤ kap) (ha : Avoid C I) : NoLong C := by
  intro f hf
  have hu : Unb Set.univ := by
    intro b
    obtain ⟨x, hx⟩ := nextD b
    exact ⟨x, trivial, hx⟩
  obtain ⟨p, _, hpm⟩ := pickSeq (fun i => (segK i).trans lk.le) hu
  obtain ⟨b, hb⟩ := boundD sizeK.le p
  obtain ⟨q, hq, hqm⟩ := pickSeq (fun i : I => (mk_set_le (Set.Iio i)).trans hi) (tailUnb b)
  apply ha (fun i => f (p i)) (fun i => f (q i))
  · exact ⟨fun _ => trivial, fun _ _ h => hf.2 _ _ (hpm h)⟩
  · exact ⟨fun _ => trivial, fun _ _ h => hf.2 _ _ (hqm h)⟩
  · exact fun i j => hf.2 _ _ ((hb i).trans (hq j))

def Child (C : Rel) (Y : Set D) (x : D) : Set D :=
  {y | y ∈ Y ∧ x < y ∧ ¬ C x y}

-- If good points were bounded, a D-long red sequence could avoid the bounded
-- blue neighbourhoods of all its earlier terms.
theorem many {C : Rel} (hn : NoLong C) {Y : Set D} (hy : Unb Y) :
    Unb {x | x ∈ Y ∧ Unb (Child C Y x)} := by
  intro b
  by_contra he
  let X := {x | x ∈ Y ∧ b < x}
  have hb (x : X) : ∃ d, ¬ ∃ y ∈ Child C Y x.val, d < y := by
    apply Classical.not_forall.mp
    exact fun h => he ⟨x.val, ⟨x.property.1, h⟩, x.property.2⟩
  choose m hm using hb
  have step (U : Set D) (hu : U ⊆ X) (hc : #U ≤ kap) :
      ∃ y ∈ X, ∀ x ∈ U, x < y ∧ C x y := by
    obtain ⟨d, hd⟩ := boundD hc (fun i => max i.val (m ⟨i.val,hu i.property⟩))
    obtain ⟨y, hyY, hyb⟩ := hy (max b d)
    obtain ⟨hby, hdy⟩ := max_lt_iff.mp hyb
    refine ⟨y, ⟨hyY, hby⟩, ?_⟩
    intro x hx
    obtain ⟨hxy, hmy⟩ := max_lt_iff.mp ((hd ⟨x,hx⟩).trans hdy)
    refine ⟨hxy, ?_⟩
    by_contra h
    exact hm ⟨x,hu hx⟩ ⟨y, ⟨hyY, hxy, h⟩, hmy⟩
  obtain ⟨f, hf⟩ := grow segD step
  exact hn f hf.all

-- Pull the colouring back along an increasing enumeration inside X.
theorem redRow {C : Rel} (h : GCH) (hb : NoLong (opp C)) {X : Set D} (hx : Unb X) :
    ∃ f : L → D, SeqIn C X f := by
  obtain ⟨p, hp, hpm⟩ := pickSeq segD hx
  let R : Rel := fun i j => C (p i) (p j)
  have hn : NoLong (opp R) := by
    intro q hq
    apply hb (fun i => p (q i))
    exact ⟨fun _ => trivial, fun i j hij =>
      ⟨hpm (hq.2 i j hij).1, (hq.2 i j hij).2⟩⟩
  obtain ⟨a, _, ha⟩ := anchors h hn
  obtain ⟨g, hg⟩ := posSeq (R := R) ha (fun _ hz _ hm => hm.2.1.mpr hz.2) segL
  exact ⟨fun i => p (g i), fun _ => hp _, fun i j hij =>
    ⟨hpm (hg.2 i j hij).1, (hg.2 i j hij).2⟩⟩

theorem rows {C : Rel} (h : GCH) (hr : NoLong C) (hb : NoLong (opp C))
    (Y : Set D) (hy : Unb Y) :
    ∃ f : L → D, SeqIn C Y f ∧ ∀ i, Unb (Child C Y (f i)) := by
  obtain ⟨f, hf⟩ := redRow h hb (many hr hy)
  exact ⟨f, ⟨fun i => (hf.1 i).1, hf.2⟩, fun i => (hf.1 i).2⟩

-- Each node is represented by its unbounded set of available vertices.
-- The child at i keeps only higher blue neighbours of row entry i.
abbrev Space := {Y : Set D // Unb Y}

def walk (root : Space) (step : Space → L → Space) (w : ℕ → L) : ℕ → Space :=
  Nat.rec (motive := fun _ => Space) root (fun n y => step y (w n))

theorem follow (root : Space) (step : Space → L → Space) (pick : Space → L) :
    ∃ w : ℕ → L, ∀ n, w n = pick (walk root step w n) := by
  let v : ℕ → Space := Nat.rec (motive := fun _ => Space) root (fun _ y => step y (pick y))
  let w := fun n => pick (v n)
  have he (n : ℕ) : walk root step w n = v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (walk root step w n) (w n) = step (v n) (w n)
      rw [ih]
  exact ⟨w, fun n => congrArg pick (he n).symm⟩

theorem walkDown (root : Space) (step : Space → L → Space)
    (hs : ∀ y i, (step y i).val ⊆ y.val) (w : ℕ → L) {m n : ℕ} (h : m ≤ n) :
    (walk root step w n).val ⊆ (walk root step w m).val := by
  induction n, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n _ ih => exact Set.Subset.trans (hs (walk root step w n) (w n)) ih

-- At each visited row a point x can select a blue neighbour if one exists.
-- The resulting path has the property that any red choice witnesses an all-red row.
theorem treeData {C : Rel} (h : GCH) (hr : NoLong C) (hb : NoLong (opp C)) (a : D) :
    ∃ r : (ℕ → L) → ℕ → L → D,
      (∀ w n, SeqIn C {x | a < x} (r w n)) ∧
      (∀ w, SeqIn (opp C) {x | a < x} (fun n => r w n (w n))) ∧
      ∀ x, ∃ w, ∀ n, C x (r w n (w n)) → ∀ i, C x (r w n i) := by
  have H (Y : Space) : ∃ f : L → D, SeqIn C Y.val f ∧ ∀ i, Unb (Child C Y.val (f i)) :=
    rows h hr hb Y.val Y.property
  choose row hrow hchild using H
  let root : Space := ⟨{x | a < x}, tailUnb a⟩
  let step : Space → L → Space := fun Y i => ⟨_, hchild Y i⟩
  have hs (Y : Space) (i : L) : (step Y i).val ⊆ Y.val := fun _ hx => hx.1
  let v := walk root step
  let r := fun w n => row (v w n)
  have hy (w : ℕ → L) (n : ℕ) (i : L) : a < r w n i :=
    walkDown root step hs w (Nat.zero_le n) ((hrow (v w n)).1 i)
  refine ⟨r, fun w n => ⟨hy w n, (hrow _).2⟩, ?_, ?_⟩
  · intro w
    refine ⟨fun n => hy w n (w n), ?_⟩
    intro m n hmn
    have hz : r w n (w n) ∈ (v w (m+1)).val :=
      walkDown root step hs w (Nat.succ_le_of_lt hmn) ((hrow (v w n)).1 (w n))
    change r w n (w n) ∈ Child C (v w m).val (r w m (w m)) at hz
    exact hz.2
  · intro x
    have opt (Y : Space) : ∃ i, C x (row Y i) → ∀ j, C x (row Y j) := by
      by_cases hh : ∀ j, C x (row Y j)
      · exact ⟨Classical.choice hasL, fun _ => hh⟩
      obtain ⟨i, hi⟩ := Classical.not_forall.mp hh
      exact ⟨i, fun he => False.elim (hi he)⟩
    choose pick hp using opt
    obtain ⟨w, hw⟩ := follow root step pick
    refine ⟨w, ?_⟩
    intro n hn
    rw [hw n] at hn
    exact hp (v w n) hn

-- First cover by paths with this property. For one positive path use a second
-- cover indexed by naturals. Zero selects the blue branch, n+1 the nth red row.
theorem tree {C : Rel} (h : GCH) (hr : NoLong C) (hb : NoLong (opp C))
    (red : Avoid C L) (blue : Avoid (opp C) ℕ) {a : D}
    (ha : Rich a) (hj : J C a Set.univ) : False := by
  obtain ⟨r, hrow, hpath, hit⟩ := treeData h hr hb a
  let Good (w : ℕ → L) : Set D := {x | ∀ n, C x (r w n (w n)) → ∀ i, C x (r w n i)}
  obtain ⟨w, hw⟩ := jointCover C a hj (paths h) Good (fun x _ => hit x)
  let Y : ℕ → Set D := fun n =>
    Nat.casesOn (motive := fun _ => Set D) n
      {x | ∀ m, ¬ C x (r w m (w m))} (fun m => {x | ∀ i, C x (r w m i)})
  have hc (x : D) (hx : x ∈ Good w) : ∃ n, x ∈ Y n := by
    by_cases ht : ∀ n, ¬ C x (r w n (w n))
    · exact ⟨0, ht⟩
    obtain ⟨n, hn⟩ := Classical.not_forall.mp ht
    exact ⟨n+1, hx n (Classical.not_not.mp hn)⟩
  obtain ⟨n, hn⟩ := jointCover C a hw (mk_nat.le.trans nl) Y hc
  cases n with
  | zero =>
    obtain ⟨f, hf⟩ := (jointSeq ha hn).2
    apply blue f _ hf.all (hpath w).all
    intro i j
    exact ⟨lt_trans (hf.1 i).2 ((hpath w).1 j), (hf.1 i).1 j⟩
  | succ n =>
    obtain ⟨f, hf⟩ := (jointSeq ha hn).1
    apply red f _ hf.all (hrow w n).all
    intro i j
    exact ⟨lt_trans (hf.1 i).2 ((hrow w n).1 j), (hf.1 i).1 j⟩

-- Concatenate by the lexicographic sum. The order isomorphism onto the range
-- gives exactly the order type required by the statement.
theorem joinClique {G : SimpleGraph D} {C : Rel}
    (hG : ∀ x y, x < y → C x y → G.Adj x y)
    {I : Type} [LinearOrder I] [WellFoundedLT I]
    (f : K → D) (g : I → D) (hf : SeqIn C Set.univ f) (hg : SeqIn C Set.univ g)
    (hfg : ∀ i j, f i < g j ∧ C (f i) (g j)) :
    ∃ s, G.IsClique s ∧ orderTypeOf s = ω_ 2 + Ordinal.type ((· < ·) : I → I → Prop) := by
  let u : K ⊕ₗ I → D := fun z => Sum.elim f g (ofLex z)
  have hp (x y : K ⊕ I) (hxy : Sum.Lex (· < ·) (· < ·) x y) :
      u (toLex x) < u (toLex y) ∧ C (u (toLex x)) (u (toLex y)) := by
    cases hxy with
    | inl h => exact hf.2 _ _ h
    | inr h => exact hg.2 _ _ h
    | sep i j => exact hfg i j
  have pair (x y : K ⊕ₗ I) (hxy : x < y) : u x < u y ∧ C (u x) (u y) :=
    hp (ofLex x) (ofLex y) hxy
  have hm : StrictMono u := fun _ _ h => (pair _ _ h).1
  have adj (x y : K ⊕ₗ I) (hxy : u x < u y) : G.Adj (u x) (u y) :=
    hG _ _ hxy (pair _ _ (hm.lt_iff_lt.mp hxy)).2
  refine ⟨Set.range u, ?_, ?_⟩
  · apply (SimpleGraph.isClique_iff G).mpr
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact adj i j hij
    · exact (adj j i hji).symm
  · have ht : orderTypeOf (Set.range u) =
        Ordinal.type (Sum.Lex ((· < ·) : K → K → Prop) ((· < ·) : I → I → Prop)) := by
      apply Ordinal.type_eq.mpr
      exact ⟨(OrderEmbedding.ofStrictMono u hm).orderIso.symm.toRelIsoLT⟩
    rw [ht, Ordinal.type_sum_lex, Ordinal.type_toType]

end
end Second

open Second

theorem conj2 (h : GCH) : OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω) := by
  intro red blue hc
  let C : Rel := red.Adj
  have redAdj : ∀ x y, x < y → C x y → red.Adj x y := fun _ _ _ he => he
  have blueAdj : ∀ x y, x < y → opp C x y → blue.Adj x y := by
    intro x y hxy he
    rw [← hc.compl_eq, SimpleGraph.compl_adj]
    exact ⟨hxy.ne, he⟩
  by_contra hn
  have ar : Avoid C L := by
    intro f g hf hg hfg
    obtain ⟨s, hs, he⟩ := joinClique redAdj f g hf hg hfg
    rw [Ordinal.type_toType] at he
    exact hn (Or.inl ⟨s, hs, he⟩)
  have ab : Avoid (opp C) ℕ := by
    intro f g hf hg hfg
    obtain ⟨s, hs, he⟩ := joinClique blueAdj f g hf hg hfg
    rw [Ordinal.type_nat_lt] at he
    exact hn (Or.inr ⟨s, hs, he⟩)
  have hr := noLong (sizeL.le.trans lk.le) ar
  have hb := noLong (mk_nat.le.trans nk) ab
  obtain ⟨a, ha, hj⟩ := joint h hb ar
  exact tree h hr hb ar ab ha hj

end OMA.S_erdos_1172

theorem OMA.solution : OMA.R_erdos_1172_R1.H2 := OMA.S_erdos_1172.conj2
