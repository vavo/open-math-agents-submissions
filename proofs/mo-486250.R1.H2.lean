import OMAReductions.R_mo_486250_R1
import Mathlib

-- Problem: Is there a pair of non-isomorphic torsion-free hyperbolic groups that have isomorphic von Neumann algebras?
-- Upstream: formal-conjectures statements/mo-486250.lean:0 (declaration OMA.S_mo_486250.main)
-- Credit: @borkchop (port). Mathematics and the original Lean: OpenAI, openai/math family 287.
/-!
Port of OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
lean/OAI/Analysis/FreeGroupFactor (theorem OAI.FreeGroupFactorMain.rankTwo : L(F_2) ≅ L(F_3), part of
family 287, An isomorphism of the free group factors, Sep 2026), plus tree-distance lemmas adapted from
lean/OAI/Analysis/Pureness/GroupAlgebra/FreeWordTreeDistance.lean. This is a port, not an independent proof.
Changes for Lean 4.33.1 / Mathlib 0df444a: modules bundled into sections, FreeGroup.induction_on case name
`one` renamed `C1`, ite/dite lemma names, a few `convert` side goals, local notation inlined,
non-simp attributes removed. Bridging lemmas added for mo-486250: commutant of right translations equals
OpenAI's double commutant of left translations (via OpenAI's zz03), free groups
are word-hyperbolic (four-point, delta = 0) and torsion-free, F_2 is not isomorphic to F_3.
-/

-- Adapted from @borkchop #167870.

/-! Bridge from OpenAI family 287 (openai/math@3344da5, Apache-2.0) to mo-486250.
The tree-distance lemmas are adapted from OAI/Analysis/Pureness/GroupAlgebra/FreeWordTreeDistance.lean. -/

namespace OAI.Port486250

open FreeGroup

section TreeDistance

variable {X : Type} [DecidableEq X]

def wtd {X : Type} [DecidableEq X] : List X → List X → ℕ
  | [], v => v.length
  | u, [] => u.length
  | a :: u, b :: v => if a = b then wtd u v else u.length + v.length + 2

lemma reduced_invRev {u : List (X × Bool)} (hu : FreeGroup.IsReduced u) :
    FreeGroup.IsReduced (FreeGroup.invRev u) := by
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [FreeGroup.reduce_invRev, hu.reduce_eq]

lemma reduced_invRev_append_of_heads_ne (a b : X × Bool)
    (u v : List (X × Bool)) (hu : FreeGroup.IsReduced (a :: u))
    (hv : FreeGroup.IsReduced (b :: v)) (hab : a ≠ b) :
    FreeGroup.IsReduced (FreeGroup.invRev (a :: u) ++ (b :: v)) := by
  apply List.IsChain.append (reduced_invRev hu) hv
  simp only [FreeGroup.invRev, List.map_cons,
    List.reverse_cons, List.getLast?_append,
    List.getLast?_singleton, Option.some_or, List.head?_cons, Option.mem_def,
    Option.some.injEq]
  intro x hx y hy
  subst x; subst y
  dsimp
  intro h
  have hb : a.2 ≠ b.2 := fun hb => hab (Prod.ext h hb)
  cases a with | mk a s => cases b with | mk b t => cases s <;> cases t <;> simp_all

theorem reduced_word_distance (u v : List (X × Bool))
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    (FreeGroup.reduce (FreeGroup.invRev u ++ v)).length = wtd u v := by
  induction u generalizing v with
  | nil => simp [wtd, hv.reduce_eq]
  | cons a u ih =>
    cases v with
    | nil => simp [wtd, (reduced_invRev hu).reduce_eq, FreeGroup.invRev_length]
    | cons b v =>
      by_cases hab : a = b
      · subst b
        have hm : FreeGroup.mk (FreeGroup.invRev (a :: u) ++ (a :: v)) =
            FreeGroup.mk (FreeGroup.invRev u ++ v) := by
          have hu' : FreeGroup.mk (a :: u) = FreeGroup.mk [a] * FreeGroup.mk u :=
            by rw [FreeGroup.mul_mk]; rfl
          have hv' : FreeGroup.mk (a :: v) = FreeGroup.mk [a] * FreeGroup.mk v :=
            by rw [FreeGroup.mul_mk]; rfl
          calc
            _ = (FreeGroup.mk (a :: u))⁻¹ * FreeGroup.mk (a :: v) := by
              rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
            _ = (FreeGroup.mk u)⁻¹ * FreeGroup.mk v := by
              rw [hu', hv', mul_inv_rev, mul_assoc, inv_mul_cancel_left]
            _ = _ := by rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
        have he' := congrArg FreeGroup.toWord hm
        simp only [FreeGroup.toWord_mk] at he'
        rw [he', wtd, if_pos rfl]
        exact ih v hu.tail hv.tail
      · rw [(reduced_invRev_append_of_heads_ne a b u v hu hv hab).reduce_eq]
        simp [wtd, hab, FreeGroup.invRev_length, List.length_append]
        omega

theorem inv_mul_length (a b : FreeGroup X) :
    (a⁻¹ * b).toWord.length = wtd a.toWord b.toWord := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_inv]
  exact reduced_word_distance _ _ FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord

lemma wtd_nil_left (v : List X) : wtd [] v = v.length := by cases v <;> rfl
lemma wtd_nil_right (u : List X) : wtd u [] = u.length := by cases u <;> rfl
lemma zz0v (a : X) (u v : List X) : wtd (a :: u) (a :: v) = wtd u v := by simp [wtd]
lemma wtd_cons_ne {a b : X} (h : a ≠ b) (u v : List X) :
    wtd (a :: u) (b :: v) = u.length + v.length + 2 := by simp [wtd, h]

lemma wtd_le (u v : List X) : wtd u v ≤ u.length + v.length := by
  induction u generalizing v with
  | nil => rw [wtd_nil_left]; simp
  | cons a u ih =>
    cases v with
    | nil => rw [wtd_nil_right]; simp
    | cons b v =>
      by_cases h : a = b
      · subst h; rw [zz0v]; have := ih v; simp only [List.length_cons]; omega
      · rw [wtd_cons_ne h]; simp only [List.length_cons]; omega

/-- The four-point condition (δ = 0) for the prefix-tree metric, with one point at the root. -/
lemma wtd_three (A B D : List X) :
    wtd A B + D.length ≤ max (A.length + wtd B D) (wtd A D + B.length) := by
  induction A generalizing B D with
  | nil =>
    rw [wtd_nil_left, wtd_nil_left]
    exact le_max_of_le_right (by omega)
  | cons a A ih =>
    cases B with
    | nil =>
      rw [wtd_nil_right, wtd_nil_left]
      exact le_max_of_le_left (by simp)
    | cons b B =>
      cases D with
      | nil =>
        have := wtd_le (a :: A) (b :: B)
        rw [wtd_nil_right]
        exact le_max_of_le_left (by simp only [List.length_nil, add_zero]; exact this)
      | cons d D =>
        have hle1 := wtd_le A B
        have hle2 := wtd_le A D
        have hle3 := wtd_le B D
        simp only [List.length_cons]
        by_cases hab : a = b
        · subst hab
          by_cases had : a = d
          · subst had
            rw [zz0v, zz0v, zz0v]
            have := ih B D
            omega
          · rw [zz0v, wtd_cons_ne had, wtd_cons_ne had]
            omega
        · by_cases had : a = d
          · subst had
            rw [wtd_cons_ne hab, zz0v, wtd_cons_ne (Ne.symm hab)]
            omega
          · by_cases hbd : b = d
            · subst hbd
              rw [wtd_cons_ne hab, zz0v, wtd_cons_ne had]
              omega
            · rw [wtd_cons_ne hab, wtd_cons_ne hbd, wtd_cons_ne had]
              omega

end TreeDistance

section Cayley

variable {X : Type} [DecidableEq X]

def gens (X : Type) [Fintype X] [DecidableEq X] : Finset (FreeGroup X) :=
  Finset.univ.image FreeGroup.of

variable [Fintype X]

lemma mem_gens {g : FreeGroup X} : g ∈ (gens X : Set (FreeGroup X)) ↔ ∃ x, FreeGroup.of x = g := by
  simp [gens]

lemma closure_gens : Subgroup.closure (gens X : Set (FreeGroup X)) = ⊤ := by
  have : (gens X : Set (FreeGroup X)) = Set.range FreeGroup.of := by
    ext g; simp [gens]
  rw [this, FreeGroup.closure_range_of]

lemma norm_step {u v : FreeGroup X} (h : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Adj u v)
    (a : FreeGroup X) : (a⁻¹ * v).toWord.length ≤ (a⁻¹ * u).toWord.length + 1 := by
  rw [SimpleGraph.mulCayley_adj] at h
  have key : (u⁻¹ * v).toWord.length = 1 := by
    rcases h.2 with h1 | h1
    · obtain ⟨x, hx⟩ := mem_gens.mp h1
      rw [← hx]; exact FreeGroup.norm_of x
    · obtain ⟨x, hx⟩ := mem_gens.mp h1
      have : u⁻¹ * v = (FreeGroup.of x)⁻¹ := by rw [hx]; group
      rw [this]
      change FreeGroup.norm _ = 1
      rw [FreeGroup.norm_inv_eq]; exact FreeGroup.norm_of x
  have hv : a⁻¹ * v = (a⁻¹ * u) * (u⁻¹ * v) := by group
  have := FreeGroup.norm_mul_le (a⁻¹ * u) (u⁻¹ * v)
  rw [← hv] at this
  change FreeGroup.norm _ ≤ FreeGroup.norm _ + 1
  change FreeGroup.norm _ = 1 at key
  omega

lemma norm_walk (a : FreeGroup X) {u v : FreeGroup X}
    (p : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Walk u v) :
    (a⁻¹ * v).toWord.length ≤ (a⁻¹ * u).toWord.length + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := norm_step h a
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma walk_word (a : FreeGroup X) (L : List (X × Bool)) :
    ∃ p : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Walk a (a * FreeGroup.mk L),
      p.length ≤ L.length := by
  induction L generalizing a with
  | nil =>
    have h1 : a = a * FreeGroup.mk [] := by
      rw [show (FreeGroup.mk [] : FreeGroup X) = 1 from rfl, mul_one]
    exact ⟨SimpleGraph.Walk.nil.copy rfl h1, by simp⟩
  | cons l L ih =>
    obtain ⟨x, bo⟩ := l
    set a' := a * FreeGroup.mk [(x, bo)] with ha'
    obtain ⟨p, hp⟩ := ih a'
    have hmk : a * FreeGroup.mk ((x, bo) :: L) = a' * FreeGroup.mk L := by
      rw [ha', mul_assoc, FreeGroup.mul_mk]; rfl
    have hadj : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Adj a a' := by
      rw [SimpleGraph.mulCayley_adj]
      have hne : FreeGroup.of x ≠ 1 := FreeGroup.of_ne_one x
      cases bo with
      | true =>
        have e : a⁻¹ * a' = FreeGroup.of x := by rw [ha']; group; rfl
        refine ⟨fun h => hne ?_, Or.inl (mem_gens.mpr ⟨x, e.symm⟩)⟩
        rw [← e, ← h, inv_mul_cancel]
      | false =>
        have e : a'⁻¹ * a = FreeGroup.of x := by
          rw [ha']
          have : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := by
            rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
          rw [this]; group
        refine ⟨fun h => hne ?_, Or.inr (mem_gens.mpr ⟨x, e.symm⟩)⟩
        rw [← e, ← h, inv_mul_cancel]
    refine ⟨(SimpleGraph.Walk.cons hadj p).copy rfl hmk.symm, ?_⟩
    simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, List.length_cons]
    omega

lemma cayley_dist (a b : FreeGroup X) :
    (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).dist a b = (a⁻¹ * b).toWord.length := by
  obtain ⟨p, hp⟩ := walk_word a (a⁻¹ * b).toWord
  have hb : a * FreeGroup.mk (a⁻¹ * b).toWord = b := by
    rw [FreeGroup.mk_toWord, mul_inv_cancel_left]
  let q := p.copy rfl hb
  have hq : q.length ≤ (a⁻¹ * b).toWord.length := by
    simp only [q, SimpleGraph.Walk.length_copy]; exact hp
  have hreach : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Reachable a b := ⟨q⟩
  obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_dist
  apply le_antisymm
  · exact (SimpleGraph.dist_le q).trans hq
  · have := norm_walk a r
    rw [inv_mul_cancel] at this
    simp only [FreeGroup.toWord_one, List.length_nil, zero_add] at this
    omega

lemma fourPoint (a b c d : FreeGroup X) :
    let dist := (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).dist
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) + 0 := by
  intro dist
  simp only [dist, cayley_dist, add_zero]
  have e1 : a⁻¹ * b = (c⁻¹ * a)⁻¹ * (c⁻¹ * b) := by group
  have e2 : a⁻¹ * d = (c⁻¹ * a)⁻¹ * (c⁻¹ * d) := by group
  have e3 : b⁻¹ * d = (c⁻¹ * b)⁻¹ * (c⁻¹ * d) := by group
  have e4 : a⁻¹ * c = (c⁻¹ * a)⁻¹ := by group
  have e5 : b⁻¹ * c = (c⁻¹ * b)⁻¹ := by group
  rw [e1, e2, e3, e4, e5, inv_mul_length (c⁻¹ * a) (c⁻¹ * b), inv_mul_length (c⁻¹ * a) (c⁻¹ * d),
    inv_mul_length (c⁻¹ * b) (c⁻¹ * d),
    FreeGroup.toWord_inv, FreeGroup.toWord_inv, FreeGroup.invRev_length, FreeGroup.invRev_length]
  exact wtd_three (c⁻¹ * a).toWord (c⁻¹ * b).toWord (c⁻¹ * d).toWord

end Cayley

theorem free_wordHyperbolic (n : ℕ) : OMA.S_mo_486250.wordHyperbolic (FreeGroup (Fin n)) :=
  ⟨gens (Fin n), closure_gens, 0, fun a b c d => fourPoint a b c d⟩

end OAI.Port486250

theorem OMA.solution : OMA.R_mo_486250_R1.H2 := OAI.Port486250.free_wordHyperbolic
