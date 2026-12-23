import OMAStatements.S_mo_368577

-- Credit: @vavo
-- MO 368577. Write the filtration plane as a graph from the slope-one
-- coordinates to the unit coordinates. Three fixed entries of the graph
-- force a diagonal intertwiner to be scalar. The last entry varies freely.

open OMA.S_mo_368577 Module Function
open scoped Classical BigOperators

namespace TateFamily
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma valNeg (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  have h := Padic.valuation_pow (-x) 2
  rw [neg_sq, Padic.valuation_pow] at h
  omega

open Polynomial in
lemma roots (p : ℕ) [Fact p.Prime] :
    ∃ u v : ℚ_[p], u + v = 1 ∧ u * v = p ∧ u ≠ 0 ∧ v ≠ 0 ∧
      u.valuation = 0 ∧ v.valuation = 1 := by
  let P : Polynomial ℤ_[p] := X ^ 2 - X + C (p : ℤ_[p])
  have h : ‖P.aeval (0 : ℤ_[p])‖ < ‖P.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simpa [P, derivative_sub, derivative_add, derivative_X_pow] using
      (show ‖(p : ℤ_[p])‖ < 1 from Padic.norm_p_lt_one)
  obtain ⟨z,hz,hsmall,_⟩ := hensels_lemma h
  have hz' : z^2 - z + (p : ℤ_[p]) = 0 := by simpa [P] using hz
  have zlt : ‖(z : ℚ_[p])‖ < 1 := by
    change ‖z‖ < 1
    simpa [P, derivative_sub, derivative_add, derivative_X_pow] using hsmall
  have prod : (1 - (z : ℚ_[p])) * z = p := by
    have e := congrArg (fun a : ℤ_[p] => (a : ℚ_[p])) hz'
    change (z : ℚ_[p]) ^ 2 - z + p = 0 at e
    rw [sub_mul, one_mul, ← pow_two, ← neg_sub ((z:ℚ_[p])^2) (z:ℚ_[p])]
    exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans e)
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : (1 - (z : ℚ_[p])) * z ≠ 0 := by rw [prod]; exact hp
  have nz := mul_ne_zero_iff.mp hn
  have val := Padic.valuation_mul nz.1 nz.2
  rw [prod, Padic.valuation_p] at val
  have nonneg : 0 ≤ (1 - (z : ℚ_[p])).valuation :=
    (Padic.norm_le_one_iff_val_nonneg _).mp (PadicInt.norm_le_one (1-z))
  have hpos : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation nz.2] at zlt
  have hlt := (zpow_lt_zpow_iff_right₀ hpos).mp
    (show (p : ℝ) ^ (-(z : ℚ_[p]).valuation) < (p : ℝ) ^ (0 : ℤ) by simpa using zlt)
  exact ⟨_, _, sub_add_cancel _ _, prod, nz.1, nz.2, by omega, by omega⟩

lemma spectrum (p : ℕ) [Fact p.Prime] : ∃ w : Space p, Spectrum w := by
  obtain ⟨u,v,hs,hp,hu,hv,eu,ev⟩ := roots p
  have ne : u ≠ v := by intro e; rw [e,ev] at eu; contradiction
  have neg : u ≠ -v := by intro e; rw [e,valNeg,ev] at eu; contradiction
  have uu : u ≠ -u := fun e => hu (neg_eq_self.mp e.symm)
  have vv : v ≠ -v := fun e => hv (neg_eq_self.mp e.symm)
  have vu : v ≠ -u := fun e => neg (by rw [e,neg_neg])
  refine ⟨![u,-u,v,-v], ?_, ?_, rfl, rfl, hs, hp, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Ne.symm ne,Ne.symm neg,Ne.symm uu,Ne.symm vv,Ne.symm vu]
  · intro i
    fin_cases i <;> simp [hu,hv]
  · intro i
    fin_cases i <;> simp [valNeg, eu, ev]

-- Apply one factor of the spectral projector at a time.
lemma isolate (w : Space p) (hw : Injective w) (W : Plane p)
    (h : ∀ x ∈ W, frob w x ∈ W) (i : Fin 4)
    (hi : ∃ x ∈ W, x i ≠ 0) : Pi.single i (1 : ℚ_[p]) ∈ W := by
  have step (S : Finset (Fin 4)) (hs : i ∉ S) :
      ∃ x ∈ W, x i ≠ 0 ∧ ∀ j ∈ S, x j = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx,hn⟩ := hi
      exact ⟨x,hx,hn,by simp⟩
    | @insert j S hj ih =>
      simp only [Finset.mem_insert,not_or] at hs
      obtain ⟨x,hx,hn,hz⟩ := ih hs.2
      refine ⟨frob w x - w j • x, W.sub_mem (h x hx) (W.smul_mem _ hx), ?_, ?_⟩
      · change w i * x i - w j * x i ≠ 0
        rw [← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (hw.ne hs.1)) hn
      · intro k hk
        change w k * x k - w j * x k = 0
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact sub_self _
        · simp [hz _ hk]
  obtain ⟨x,hx,hn,hz⟩ := step (Finset.univ.erase i) (by simp)
  have eq : (x i)⁻¹ • x = Pi.single i (1 : ℚ_[p]) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [hn]
    · simp [hji, hz j (by simp [hji])]
  rw [← eq]
  exact W.smul_mem _ hx

def supp (W : Plane p) := {i : Fin 4 | ∃ x ∈ W, x i ≠ 0}

def coords (W : Plane p) : W →ₗ[ℚ_[p]] (supp W → ℚ_[p]) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma off (W : Plane p) (x : Space p) (hx : x ∈ W) {i : Fin 4}
    (hi : i ∉ supp W) : x i = 0 := by
  by_contra hn
  exact hi ⟨x,hx,hn⟩

lemma coordsBij (w : Space p) (hw : Injective w) (W : Plane p)
    (h : ∀ x ∈ W, frob w x ∈ W) : Bijective (coords W) := by
  constructor
  · intro x y e
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ supp W
    · exact congrFun e ⟨i,hi⟩
    · exact (off W x x.property hi).trans (off W y y.property hi).symm
  · intro y
    let b (i : supp W) : Space p := y i • Pi.single i.val (1 : ℚ_[p])
    have mem : ∑ i, b i ∈ W := by
      apply W.sum_mem
      intro i _
      exact W.smul_mem _ (isolate w hw W h i.val i.property)
    refine ⟨⟨_,mem⟩,?_⟩
    funext i
    change (∑ j, b j) i.val = y i
    simp [Finset.sum_apply,b,Pi.single_apply,Subtype.val_inj]

lemma valProd {I : Type} (v : I → ℚ_[p]) (nz : ∀ i, v i ≠ 0) (S : Finset I) :
    (∏ i ∈ S, v i).valuation = ∑ i ∈ S, (v i).valuation := by
  induction S using Finset.induction_on with
  | empty => simp [Padic.valuation_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Padic.valuation_mul (nz a)
      (Finset.prod_ne_zero_iff.mpr fun i _ => nz i), ih]

lemma valDiagonal {I : Type} [Fintype I] (v : I → ℚ_[p]) (nz : ∀ i, v i ≠ 0)
    (g : (I → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p]))
    (hg : ∀ x i, g x i = v i * x i) :
    (LinearMap.det g).valuation = ∑ i, (v i).valuation := by
  have e : LinearMap.toMatrix' g = Matrix.diagonal v := by
    ext i j
    rw [LinearMap.toMatrix'_apply, hg, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [← LinearMap.det_toMatrix', e, Matrix.det_diagonal, valProd v nz]

lemma valRestrict (w : Space p) (hw : Spectrum w) (W : Plane p)
    (h : ∀ x ∈ W, frob w x ∈ W) :
    (LinearMap.det ((frob w).restrict h)).valuation =
      ∑ i : supp W, (w i.val).valuation := by
  let e := LinearEquiv.ofBijective (coords W) (coordsBij w hw.1 W h)
  rw [← LinearMap.det_conj _ e]
  apply valDiagonal (fun i : supp W => w i.val) (fun i => hw.2.1 i.val)
  intro x i
  change w i.val * (e.symm x).val i.val = w i.val * x i
  exact congrArg (w i.val * ·) (congrFun (e.apply_symm_apply x) i)

def graph (t : ℚ_[p]) : Plane p where
  carrier := {x | x 0 = t * x 2 + x 3 ∧ x 1 = x 2 + x 3}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x 0 = t * x 2 + x 3 ∧ x 1 = x 2 + x 3 at hx
    change y 0 = t * y 2 + y 3 ∧ y 1 = y 2 + y 3 at hy
    change x 0 + y 0 = t * (x 2 + y 2) + (x 3 + y 3) ∧
      x 1 + y 1 = (x 2 + y 2) + (x 3 + y 3)
    rw [hx.1,hy.1,hx.2,hy.2]
    constructor <;> ring
  smul_mem' := by
    intro c x hx
    change x 0 = t * x 2 + x 3 ∧ x 1 = x 2 + x 3 at hx
    change c * x 0 = t * (c * x 2) + c * x 3 ∧ c * x 1 = c * x 2 + c * x 3
    rw [hx.1,hx.2]
    constructor <;> ring

lemma memGraph {t : ℚ_[p]} {x : Space p} :
    x ∈ graph t ↔ x 0 = t * x 2 + x 3 ∧ x 1 = x 2 + x 3 := Iff.rfl

lemma determined (t : ℚ_[p]) {x y : Space p} (hx : x ∈ graph t) (hy : y ∈ graph t)
    (e : x 2 = y 2) (f : x 3 = y 3) : x = y := by
  rw [memGraph] at hx hy
  funext i
  fin_cases i <;> simp [hx.1,hx.2,hy.1,hy.2,e,f]

lemma graphDim (t : ℚ_[p]) : finrank ℚ_[p] (graph t) = 2 := by
  let q : graph t →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
    { toFun := fun x => ![x.val 2,x.val 3]
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }
  have hq : Bijective q := by
    constructor
    · intro x y e
      exact Subtype.ext (determined t x.property y.property (congrFun e 0) (congrFun e 1))
    · intro y
      refine ⟨⟨![t*y 0+y 1,y 0+y 1,y 0,y 1],memGraph.mpr ⟨rfl,rfl⟩⟩,?_⟩
      funext i
      fin_cases i <;> rfl
  simpa [Module.finrank_pi] using (LinearEquiv.ofBijective q hq).finrank_eq

lemma admissible (w : Space p) (hw : Spectrum w) (t : ℚ_[p]) :
    Admissible w (graph t) := by
  have hv := hw.2.2.2.2.2.2
  constructor
  · rw [graphDim, valDiagonal w hw.2.1 (frob w) (fun _ _ => rfl)]
    simp only [hv]
    decide
  intro W h
  rw [valRestrict w hw W h]
  let I := {i : supp W // 2 ≤ i.val.val}
  let q : ↥(W ⊓ graph t) →ₗ[ℚ_[p]] (I → ℚ_[p]) :=
    { toFun := fun x i => x.val i.val.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Injective q := by
    intro x y e
    have eq (i : Fin 4) (hi : 2 ≤ i.val) : x.val i = y.val i := by
      by_cases m : i ∈ supp W
      · exact congrFun e ⟨⟨i,m⟩,hi⟩
      · exact (off W _ x.property.1 m).trans (off W _ y.property.1 m).symm
    exact Subtype.ext (determined t x.property.2 y.property.2 (eq 2 (by decide)) (eq 3 (by decide)))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi] at bound
  simp only [hv, Finset.sum_boole]
  change finrank ℚ_[p] ↥(W ⊓ graph t) ≤ Fintype.card {i : supp W // 2 ≤ i.val.val} at bound
  rw [Fintype.card_subtype] at bound
  exact_mod_cast bound

lemma surface (w : Space p) (hw : Spectrum w) (t : ℚ_[p]) : SurfaceData w (graph t) := by
  refine ⟨graphDim t, admissible w hw t, ?_, ?_⟩
  · intro x y
    have m := hw.2.2.2.2.2.1
    simp only [symp, frob, LinearMap.coe_mk, AddHom.coe_mk, hw.2.2.1, hw.2.2.2.1]
    rw [← m]
    ring
  · intro x hx y hy
    rw [memGraph] at hx hy
    unfold symp
    rw [hx.1,hx.2,hy.1,hy.2]
    ring

lemma diagonal (w : Space p) (hw : Injective w) (f : Space p →ₗ[ℚ_[p]] Space p)
    (hf : ∀ x, f (frob w x) = frob w (f x)) :
    ∃ d : Space p, ∀ x i, f x i = d i * x i := by
  let b (j : Fin 4) : Space p := Pi.single j (1 : ℚ_[p])
  have hv (j : Fin 4) : frob w (b j) = w j • b j := by
    funext i
    change w i * b j i = w j * b j i
    by_cases e : i = j <;> simp [b,e]
  have van (i j : Fin 4) (ne : j ≠ i) : f (b j) i = 0 := by
    have e := hf (b j)
    rw [hv, map_smul] at e
    have h : w j * f (b j) i = w i * f (b j) i := congrFun e i
    exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self] :
      (w j - w i) * f (b j) i = 0)).resolve_left (sub_ne_zero.mpr (hw.ne ne))
  refine ⟨fun i => f (b i) i, ?_⟩
  intro x i
  have decomp : x = ∑ j, x j • b j := by
    funext k
    simp [Finset.sum_apply,b,Pi.single_apply]
  calc
    f x i = f (∑ j, x j • b j) i := congrArg (fun z => f z i) decomp
    _ = ∑ j, x j * f (b j) i := by simp [map_sum,Finset.sum_apply]
    _ = f (b i) i * x i := by
      rw [Finset.sum_eq_single i, mul_comm]
      · intro j _ ne
        rw [van _ _ ne, mul_zero]
      · simp

lemma scalars {w : Space p} (hw : Spectrum w) {t s : ℚ_[p]}
    {f : Space p →ₗ[ℚ_[p]] Space p} (h : Morphism w (graph t) (graph s) f) :
    ∃ c : ℚ_[p], (∀ x, f x = c • x) ∧ (c = 0 ∨ t = s) := by
  obtain ⟨d,hd⟩ := diagonal w hw.1 f h.1
  have ha := memGraph.mp (h.2 ![t,1,1,0] (by simp [memGraph]))
  have hb := memGraph.mp (h.2 ![1,1,0,1] (by simp [memGraph]))
  simp [hd] at ha hb
  have same (i : Fin 4) : d i = d 3 := by
    fin_cases i
    · exact hb.1
    · exact hb.2
    · exact ha.2.symm.trans hb.2
    · rfl
  refine ⟨d 3, ?_, ?_⟩
  · intro x
    funext i
    exact (hd x i).trans (congrArg (· * x i) (same i))
  · by_cases hz : d 3 = 0
    · exact Or.inl hz
    · right
      apply mul_left_cancel₀ hz
      rw [mul_comm (d 3) s, ← same 0, ha.1, same 0, same 2]

end
end TateFamily

open TateFamily

theorem OMA.solution : type_of% @OMA.S_mo_368577.main := by
  intro p hp
  let : PerfectSpace ℚ_[p] := perfectSpace_of_module ℚ_[p] ℚ_[p]
  obtain ⟨a, _, _, ha⟩ := Perfect.exists_nat_bool_injection (PerfectSpace.univ_perfect ℚ_[p])
    (Set.univ_nonempty : (Set.univ : Set ℚ_[p]).Nonempty)
  obtain ⟨w, hw⟩ := spectrum p
  refine ⟨w,fun i => graph (a i),hw,fun i => surface w hw (a i),?_⟩
  intro i j f hf
  obtain ⟨c,hc,he⟩ := scalars hw hf
  refine ⟨?_,c,hc⟩
  intro ne
  have hz := he.resolve_right (ha.ne ne)
  apply LinearMap.ext
  intro x
  rw [hc, hz, zero_smul, LinearMap.zero_apply]
