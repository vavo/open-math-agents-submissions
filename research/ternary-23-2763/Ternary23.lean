import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.InformationTheory.Hamming

/-!
A necessary condition for a dimension-eight length-23 ternary code of distance at least 11.
The theorem toLift reduces the question to a small coordinate projection, a shortened code
and linear lifts satisfying an explicit distance bound. It leaves the finite exclusions open.
-/

namespace Ternary23

abbrev F := ZMod 3
abbrev V := Fin 23 → F
abbrev Triples := ↥((Finset.univ : Finset (Fin 23)).powersetCard 3)
abbrev Signed := Σ s : Triples, ↥s.val → Bool

lemma triple_size (s : Triples) : s.val.card = 3 :=
  (Finset.mem_powersetCard.mp s.property).2

lemma enough : Fintype.card (Fin 8 → F) < Fintype.card Signed := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_sigma]
  have h (s : Triples) : Fintype.card (↥s.val → Bool) = 8 := by
    rw [Fintype.card_fun, Fintype.card_coe, triple_size, Fintype.card_bool]
    rfl
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp only [Triples, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  decide

def signedWord (x : Signed) (i : Fin 23) : F :=
  if h : i ∈ x.1.val then (if x.2 ⟨i,h⟩ then 1 else 2) else 0

lemma signed_support (x : Signed) (i : Fin 23) :
    signedWord x i ≠ 0 ↔ i ∈ x.1.val := by
  by_cases h : i ∈ x.1.val
  · refine iff_of_true ?_ h
    rw [signedWord, dif_pos h]
    split <;> decide
  · simp [signedWord, h]

lemma signed_inj : Function.Injective signedWord := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  have he : s = t := by
    apply Subtype.ext
    ext i
    exact (signed_support ⟨s,x⟩ i).symm.trans (by rw [h]; exact signed_support ⟨t,y⟩ i)
  subst t
  suffices x = y by rw [this]
  funext i
  have e := congrFun h i.val
  simp only [signedWord, dif_pos i.property, Subtype.coe_eta] at e
  cases hx : x i <;> cases hy : y i <;> first | rfl | (simp [hx,hy] at e; revert e; decide)

lemma shortKernel (f : V →ₗ[F] (Fin 8 → F)) :
    ∃ x : V, x ≠ 0 ∧ f x = 0 ∧ (Finset.univ.filter fun i => x i ≠ 0).card ≤ 6 := by
  obtain ⟨a,b,hab,h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => f (signedWord x)) enough
  refine ⟨signedWord a - signedWord b, sub_ne_zero.mpr (signed_inj.ne hab), ?_, ?_⟩
  · rw [map_sub, h, sub_self]
  apply le_trans (b := (a.1.val ∪ b.1.val).card)
  · apply Finset.card_le_card
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    by_contra e
    simp only [Finset.mem_union, not_or] at e
    exact hn (by simp [signedWord, e.1, e.2])
  · exact (Finset.card_union_le _ _).trans (by rw [triple_size, triple_size])

theorem shortDual (C : Submodule F V) (h : Module.finrank F C = 8) :
    ∃ x : V, x ≠ 0 ∧ hammingNorm x ≤ 6 ∧
      ∀ y ∈ C, (∑ i, x i * y i) = 0 := by
  classical
  let B := Module.finBasisOfFinrankEq F C h
  let f : V →ₗ[F] (Fin 8 → F) :=
    { toFun := fun x k => ∑ i, x i * (B k).val i
      map_add' := by
        intro x y
        funext k
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext k
        simp [mul_assoc, Finset.mul_sum] }
  obtain ⟨x,hx,hf,hw⟩ := shortKernel f
  refine ⟨x,hx,hw,?_⟩
  let g : C →ₗ[F] F :=
    { toFun := fun y => ∑ i, x i * y.val i
      map_add' := by
        intro y z
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        simp [Finset.mul_sum, mul_left_comm] }
  have hg : g = 0 := by
    apply B.ext
    intro k
    exact congrFun hf k
  intro y hy
  exact DFunLike.congr_fun hg (⟨y,hy⟩ : C)

def restrictTo (C : Submodule F V) (s : Finset (Fin 23)) :
    C →ₗ[F] (↥s → F) where
  toFun y i := y.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smallFailure (C : Submodule F V) (h : Module.finrank F C = 8) :
    ∃ s : Finset (Fin 23), s.card ≤ 6 ∧ ¬ Function.Surjective (restrictTo C s) := by
  obtain ⟨x,hx,hw,ho⟩ := shortDual C h
  let s := Finset.univ.filter fun i => x i ≠ 0
  refine ⟨s,hw,?_⟩
  intro sur
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨y,hy⟩ := sur (fun i => if i.val = j then 1 else 0)
  have onS (i : Fin 23) (hi : x i ≠ 0) : y.val i = if i = j then 1 else 0 :=
    congrFun hy ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hz := ho y.val y.property
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hz
  · simp [onS j hj, hj] at hz
  · intro i _ hne
    by_cases hi : x i = 0
    · simp [hi]
    · simp [onS i hi, hne]

theorem shortestFailure (C : Submodule F V) (h : Module.finrank F C = 8) :
    ∃ s : Finset (Fin 23), 1 ≤ s.card ∧ s.card ≤ 6 ∧
      Module.finrank F (restrictTo C s).range + 1 = s.card ∧
      Module.finrank F (restrictTo C s).ker + s.card = 9 ∧
      ∀ t : Finset (Fin 23), t.card < s.card → Function.Surjective (restrictTo C t) := by
  classical
  obtain ⟨u,hu,fu⟩ := smallFailure C h
  let P := fun n => ∃ s : Finset (Fin 23), s.card = n ∧ ¬ Function.Surjective (restrictTo C s)
  have hex : ∃ n, P n := ⟨_,u,rfl,fu⟩
  obtain ⟨s,hs,fs⟩ := Nat.find_spec hex
  have h6 : s.card ≤ 6 := hs.le.trans ((Nat.find_min' hex ⟨u,rfl,fu⟩).trans hu)
  have low (t : Finset (Fin 23)) (ht : t.card < s.card) :
      Function.Surjective (restrictTo C t) := by
    by_contra e
    exact ht.not_ge (hs.le.trans (Nat.find_min' hex ⟨t,rfl,e⟩))
  have upper := Submodule.finrank_lt (mt LinearMap.range_eq_top.mp fs)
  rw [Module.finrank_pi, Fintype.card_coe] at upper
  have pos : 1 ≤ s.card := by omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
  let t := s.erase j
  have ht : t.card = s.card - 1 := Finset.card_erase_of_mem hj
  have st := low t (by omega)
  have a := (restrictTo C s).finrank_range_add_finrank_ker
  have b := (restrictTo C t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr st, finrank_top, Module.finrank_pi, Fintype.card_coe] at b
  have incl : (restrictTo C s).ker ≤ (restrictTo C t).ker := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    funext i
    exact congrFun hy ⟨i.val,(Finset.mem_erase.mp i.property).2⟩
  have rank := Submodule.finrank_mono incl
  exact ⟨s,pos,h6,by omega,by omega,low⟩

lemma weightSplit (s : Finset (Fin 23)) (C : Submodule F V) (y : C) :
    hammingNorm (restrictTo C s y) + hammingNorm (restrictTo C sᶜ y) = hammingNorm y.val := by
  let W := Finset.univ.filter fun i => y.val i ≠ 0
  have part (t : Finset (Fin 23)) :
      hammingNorm (restrictTo C t y) = (W.filter fun i => i ∈ t).card := by
    unfold hammingNorm
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,i.property⟩
    · intro i _ j _ hh
      exact Subtype.ext hh
    · intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨i,h2⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp h1).2⟩,rfl⟩
  rw [part,part]
  have eq : (W.filter fun i => i ∈ sᶜ) = (W.filter fun i => i ∉ s) := by
    ext i
    simp
  rw [eq]
  exact Finset.card_filter_add_card_filter_not (s := W) (fun i => i ∈ s)

lemma noAxis (C : Submodule F V) (s : Finset (Fin 23))
    (hr : Module.finrank F (restrictTo C s).range + 1 = s.card)
    (low : ∀ t : Finset (Fin 23), t.card < s.card → Function.Surjective (restrictTo C t))
    (i : ↥s) : Pi.single i (1 : F) ∉ (restrictTo C s).range := by
  rintro ⟨x,hx⟩
  have sur : Function.Surjective (restrictTo C s) := by
    intro y
    let t := s.erase i.val
    have ht : t.card < s.card := Finset.card_erase_lt_of_mem i.property
    obtain ⟨z,hz⟩ := low t ht (fun j => y ⟨j.val,(Finset.mem_erase.mp j.property).2⟩)
    refine ⟨z + (y i - restrictTo C s z i) • x,?_⟩
    rw [map_add,map_smul,hx]
    funext j
    by_cases e : j = i
    · subst j
      simp
    · have ne : j.val ≠ i.val := fun f => e (Subtype.ext f)
      have hj : restrictTo C s z j = y j :=
        congrFun hz ⟨j.val,Finset.mem_erase.mpr ⟨ne,j.property⟩⟩
      simp [e,hj]
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe] at hr
  omega

theorem toLift (C : Submodule F V) (h : Module.finrank F C = 8)
    (hd : ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x) :
    ∃ s : Finset (Fin 23), 1 ≤ s.card ∧ s.card ≤ 6 ∧
    ∃ H : Submodule F (↥s → F), Module.finrank F H + 1 = s.card ∧
    (∀ i : ↥s, Pi.single i (1 : F) ∉ H) ∧
    ∃ D : Submodule F (↥(sᶜ : Finset (Fin 23)) → F), Module.finrank F D + s.card = 9 ∧
    (∀ y ∈ D, y ≠ 0 → 11 ≤ hammingNorm y) ∧
    ∃ L : H →ₗ[F] (↥(sᶜ : Finset (Fin 23)) → F),
      ∀ m : H, m ≠ 0 → ∀ z ∈ D, 11 ≤ hammingNorm m.val + hammingNorm (L m + z) := by
  obtain ⟨s,h1,h6,hr,hk,low⟩ := shortestFailure C h
  let p := restrictTo C s
  let q := restrictTo C sᶜ
  let r := q.comp p.ker.subtype
  have hp (y : p.ker) : p y.val = 0 := LinearMap.mem_ker.mp y.property
  have hinj : Function.Injective r := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrFun ((hp x).trans (hp y).symm) ⟨i,hi⟩
    · exact congrFun e ⟨i,Finset.mem_compl.mpr hi⟩
  refine ⟨s,h1,h6,p.range,hr,noAxis C s hr low,r.range,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    exact hk
  · rintro _ ⟨y,rfl⟩ ne
    have nz : y.val.val ≠ 0 := by
      intro e
      have : y = 0 := Subtype.ext (Subtype.ext e)
      exact ne (this ▸ r.map_zero)
    have lb := hd _ y.val.property nz
    rw [← weightSplit s C y.val, hp y,hammingNorm_zero,zero_add] at lb
    exact lb
  obtain ⟨l,hl⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  refine ⟨q.comp l,?_⟩
  rintro m hm _ ⟨z,rfl⟩
  have hm' : p (l m) = m.val := congrArg Subtype.val (DFunLike.congr_fun hl m)
  have he : p (l m + z.val) = m.val := by rw [map_add,hm',hp,add_zero]
  have nz : (l m + z.val).val ≠ 0 := by
    intro e
    have ze : l m + z.val = 0 := Subtype.ext e
    rw [ze,map_zero] at he
    exact hm (Subtype.ext he.symm)
  have lb := hd _ (l m + z.val).property nz
  rw [← weightSplit s C (l m + z.val), he, map_add] at lb
  exact lb

end Ternary23
