import OMAStatements.S_mo_421707
import Mathlib

namespace OMA.S_mo_421707

private abbrev FullBinary := (Fin 2 → Bool) → Bool
private abbrev BinaryFormula (V : Type) := Formula FullBinary (fun _ => 2) V

private def combine {V : Type} (op : FullBinary) (s t : BinaryFormula V) :
    BinaryFormula V := Formula.app op ![s, t]

private theorem combine_eval {V : Type} (op : FullBinary)
    (s t : BinaryFormula V) (v : V → Bool) :
    (combine op s t).eval (fun c => c) v =
      op ![s.eval (fun c => c) v, t.eval (fun c => c) v] := by
  change op (fun i => (![s, t] i).eval (fun c => c) v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem rename_eval {V W : Type} (s : BinaryFormula V) (rename : V → W)
    (v : W → Bool) :
    (s.subst (fun j => Formula.var (rename j))).eval (fun c => c) v =
      s.eval (fun c => c) (fun j => v (rename j)) := by
  induction s with
  | var _ => rfl
  | app op _ ih => exact congrArg op (funext ih)

private theorem fullBinary_complete :
    Complete (arity := fun _ : FullBinary => 2) (fun c => c) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn f
    cases n with
    | zero =>
      let op : FullBinary := fun b => f (fun _ => b 0)
      refine ⟨combine op (Formula.var 0) (Formula.var 0), ?_⟩
      intro v
      rw [combine_eval]
      dsimp [op, Formula.eval]
      exact congrArg f (funext (fun i => by fin_cases i; rfl))
    | succ m =>
      obtain ⟨yes, hy⟩ := ih (by omega) (fun v => f (Fin.cons true v))
      obtain ⟨no, hno⟩ := ih (by omega) (fun v => f (Fin.cons false v))
      let yes' := yes.subst (fun i => Formula.var i.succ)
      let no' := no.subst (fun i => Formula.var i.succ)
      let x : BinaryFormula (Fin (m + 2)) := Formula.var 0
      let neg (b : Fin 2 → Bool) := !(b 0)
      let both (b : Fin 2 → Bool) := b 0 && b 1
      let either (b : Fin 2 → Bool) := b 0 || b 1
      refine ⟨combine either (combine both x yes') (combine both (combine neg x x) no'), ?_⟩
      intro v
      simp only [combine_eval, yes', no', rename_eval, hy, hno]
      have he : Fin.cons (v 0) (fun i => v i.succ) = v := Fin.cons_self_tail v
      rw [← he] at ⊢
      cases hv : v 0 <;> simp [either, both, neg, x, Formula.eval]

private theorem constantRoot_reducible {C : Type}
    (sem : C → (Fin 2 → Bool) → Bool) (root : C)
    (hroot : ∀ b : Fin 2 → Bool, sem root b = true)
    (children : Fin 2 → Formula C (fun _ => 2) ℕ)
    (hsize : 3 < (Formula.app (arity := fun _ : C => 2) root children).size) :
    ¬ IsIrreducible (arity := fun _ => 2) sem (Formula.app (arity := fun _ : C => 2) root children) := by
  intro hirr
  let template : Formula C (fun _ => 2) ℕ :=
    Formula.app (arity := fun _ : C => 2) root (fun j => Formula.var j.val)
  let replace (j : ℕ) := if j = 0 then children 0 else children 1
  refine hirr ⟨template, replace, ?_, ?_, ?_⟩
  · intro val
    exact hroot (fun i => val i.val)
  · have hs : template.size = 3 := by simp [template, Formula.size]
    simpa only [hs] using hsize
  · change Formula.app (arity := fun _ : C => 2) root (fun i => replace i.val) = Formula.app (arity := fun _ : C => 2) root children
    congr 1
    funext i
    fin_cases i <;> rfl

private noncomputable def rename (σ : Equiv.Perm ℕ) (φ : BinaryFormula ℕ) : BinaryFormula ℕ :=
  φ.subst (fun j => Formula.var (σ j))

private theorem rename_id (φ : BinaryFormula ℕ) : rename (Equiv.refl ℕ) φ = φ := by
  induction φ with
  | var _ => rfl
  | app op _ ih =>
    exact congrArg (Formula.app (arity := fun _ : FullBinary => 2) op) (funext ih)

private theorem rename_trans (φ : BinaryFormula ℕ) (σ τ : Equiv.Perm ℕ) :
    rename τ (rename σ φ) = rename (σ.trans τ) φ := by
  induction φ with
  | var _ => rfl
  | app op _ ih =>
    exact congrArg (Formula.app (arity := fun _ : FullBinary => 2) op) (funext ih)

private theorem orbit_rename (φ : BinaryFormula ℕ) (σ : Equiv.Perm ℕ) :
    renamingOrbit (rename σ φ) = renamingOrbit φ := by
  ext ψ
  change (∃ τ, rename τ (rename σ φ) = ψ) ↔ ∃ τ, rename τ φ = ψ
  constructor
  · rintro ⟨τ, h⟩
    exact ⟨σ.trans τ, (rename_trans φ σ τ).symm.trans h⟩
  · rintro ⟨τ, h⟩
    refine ⟨σ.symm.trans τ, ?_⟩
    rw [rename_trans]
    have he : σ.trans (σ.symm.trans τ) = τ := by ext j; simp
    rwa [he]

private noncomputable def usedLabels (φ : BinaryFormula ℕ) : Finset ℕ :=
  Formula.rec (motive := fun _ => Finset ℕ)
    (fun j => {j}) (fun _ _ children => children 0 ∪ children 1) φ

private theorem variables_card_le_size (φ : BinaryFormula ℕ) :
    (usedLabels φ).card ≤ φ.size := by
  induction φ with
  | var j => simp [usedLabels, Formula.size]
  | app op children ih =>
    change (usedLabels (children 0) ∪ usedLabels (children 1)).card ≤
      1 + ∑ i, (children i).size
    rw [Fin.sum_univ_two]
    have h0 := ih 0
    have h1 := ih 1
    exact (Finset.card_union_le _ _).trans (by omega)

private theorem normalize_variables (φ : BinaryFormula ℕ) :
    ∃ σ : Equiv.Perm ℕ, ∀ j ∈ usedLabels φ, σ j < φ.size := by
  classical
  let e := Fintype.equivFin ↥(usedLabels φ)
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair
    (Subtype.val : ↥(usedLabels φ) → ℕ) (fun j => (e j).val)
    Subtype.val_injective (Fin.val_injective.comp e.injective)
  refine ⟨σ, fun j hj => ?_⟩
  rw [hs ⟨j, hj⟩]
  exact (e ⟨j,hj⟩).isLt.trans_le (by simpa using variables_card_le_size φ)

open Set in
private noncomputable def boundedFormulas (labels : ℕ) : ℕ → Set (BinaryFormula ℕ)
  | 0 => Formula.var '' Iio labels
  | depth + 1 => Formula.var '' Iio labels ∪
      (fun p : FullBinary × BinaryFormula ℕ × BinaryFormula ℕ => combine p.1 p.2.1 p.2.2) ''
        (univ ×ˢ (boundedFormulas labels depth ×ˢ boundedFormulas labels depth))

private theorem boundedFormulas_finite (labels depth : ℕ) :
    (boundedFormulas labels depth).Finite := by
  induction depth with
  | zero => exact (Set.finite_Iio _).image _
  | succ depth hd =>
    exact ((Set.finite_Iio labels).image _).union
      ((Set.finite_univ.prod (hd.prod hd)).image _)

private theorem size_app (op : FullBinary) (children : Fin 2 → BinaryFormula ℕ) :
    (Formula.app (arity := fun _ : FullBinary => 2) op children).size =
      1 + (children 0).size + (children 1).size := by
  change 1 + (∑ i, (children i).size) = _
  rw [Fin.sum_univ_two, Nat.add_assoc]

private theorem size_pos (φ : BinaryFormula ℕ) : 0 < φ.size := by
  cases φ with
  | var _ => simp [Formula.size]
  | app op children => rw [size_app]; omega

private theorem mem_boundedFormulas (labels depth : ℕ) (φ : BinaryFormula ℕ)
    (hs : φ.size ≤ depth + 1) (hl : ∀ j ∈ usedLabels φ, j < labels) :
    φ ∈ boundedFormulas labels depth := by
  induction depth generalizing φ with
  | zero =>
    cases φ with
    | var j => exact ⟨j, hl j (by simp [usedLabels]), rfl⟩
    | app op children =>
      rw [size_app] at hs
      have h0 := size_pos (children 0)
      omega
  | succ d ih =>
    cases φ with
    | var j => exact Or.inl ⟨j, hl j (by simp [usedLabels]), rfl⟩
    | app op children =>
      rw [size_app] at hs
      change ∀ j ∈ usedLabels (children 0) ∪ usedLabels (children 1), j < labels at hl
      have h0 := ih (children 0) (by omega) (fun j hj => hl j (Finset.mem_union_left _ hj))
      have h1 := ih (children 1) (by omega) (fun j hj => hl j (Finset.mem_union_right _ hj))
      refine Or.inr ⟨(op, children 0, children 1), ⟨Set.mem_univ _, h0, h1⟩, ?_⟩
      exact congrArg (Formula.app (arity := fun _ : FullBinary => 2) op)
        (funext fun i => by fin_cases i <;> rfl)

private theorem size_rename (φ : BinaryFormula ℕ) (σ : Equiv.Perm ℕ) :
    (rename σ φ).size = φ.size := by
  induction φ with
  | var _ => rfl
  | app op children ih =>
    change (Formula.app (arity := fun _ : FullBinary => 2) op (fun i => rename σ (children i))).size = _
    rw [size_app, size_app, ih 0, ih 1]

private theorem usedLabels_rename (φ : BinaryFormula ℕ) (σ : Equiv.Perm ℕ) :
    usedLabels (rename σ φ) = (usedLabels φ).image σ := by
  classical
  induction φ with
  | var j => exact (Finset.image_singleton σ j).symm
  | app op children ih =>
    change usedLabels (rename σ (children 0)) ∪ usedLabels (rename σ (children 1)) =
      (usedLabels (children 0) ∪ usedLabels (children 1)).image σ
    rw [ih 0, ih 1, Finset.image_union]

private theorem orbitImage_finite (P : BinaryFormula ℕ → Prop) (n : ℕ) :
    (renamingOrbit '' {φ | φ.size = n ∧ P φ}).Finite := by
  apply ((boundedFormulas_finite n n).image renamingOrbit).subset
  rintro _ ⟨φ, ⟨hs, _⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := normalize_variables φ
  refine ⟨rename σ φ, mem_boundedFormulas n n _ (by rw [size_rename, hs]; omega) ?_, orbit_rename _ _⟩
  intro j hj
  rw [usedLabels_rename] at hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  simpa only [hs] using hσ k hk

private abbrev Taut (φ : BinaryFormula ℕ) := IsTautology (fun c => c) φ
private abbrev Irr (φ : BinaryFormula ℕ) := Taut φ ∧ IsIrreducible (fun c => c) φ

private abbrev trueOp : FullBinary := fun _ => true

private def IsTrueRoot (φ : BinaryFormula ℕ) : Prop :=
  ∃ children : Fin 2 → BinaryFormula ℕ,
    φ = Formula.app (arity := fun _ : FullBinary => 2) trueOp children

private abbrev orbitSet (P : BinaryFormula ℕ → Prop) (n : ℕ) :=
  renamingOrbit '' {φ | φ.size = n ∧ P φ}

private def changeRoot (op : FullBinary) : BinaryFormula ℕ → BinaryFormula ℕ
  | .var j => .var j
  | .app _ children => .app op children

private theorem changeRoot_orbit (φ : BinaryFormula ℕ) (op : FullBinary) :
    renamingOrbit (changeRoot op φ) = changeRoot op '' renamingOrbit φ := by
  ext ψ
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨rename σ φ, ⟨σ, rfl⟩, by
      change rename σ (changeRoot op φ) = ψ at hσ
      convert hσ using 1; cases φ <;> rfl⟩
  · rintro ⟨_, ⟨σ, rfl⟩, h⟩
    refine ⟨σ, ?_⟩
    change changeRoot op (rename σ φ) = ψ at h
    change rename σ (changeRoot op φ) = ψ
    convert h using 1; cases φ <;> rfl

private theorem trueRoot_taut {φ : BinaryFormula ℕ} (h : IsTrueRoot φ) : Taut φ := by
  obtain ⟨_, rfl⟩ := h
  intro v
  rfl

private theorem irr_disjoint_trueRoot (n : ℕ) (hn : 3 < n) :
    Disjoint (orbitSet Irr n) (orbitSet IsTrueRoot n) := by
  refine Set.disjoint_left.2 ?_
  rintro S ⟨φ, ⟨hs, _, hirr⟩, he⟩ ⟨ψ, ⟨_, children, rfl⟩, he'⟩
  have hp : φ ∈ renamingOrbit φ := ⟨Equiv.refl ℕ, rename_id φ⟩
  rw [he, ← he'] at hp
  obtain ⟨σ, hσ⟩ := hp
  change rename σ (Formula.app (arity := fun _ : FullBinary => 2) trueOp children) = φ at hσ
  subst φ
  exact constantRoot_reducible (fun c => c) trueOp (fun _ => rfl)
    (fun i => rename σ (children i)) (hs ▸ hn) hirr

private theorem ncard_irr_add_true_le_taut (n : ℕ) (hn : 3 < n) :
    (orbitSet Irr n).ncard + (orbitSet IsTrueRoot n).ncard ≤ (orbitSet Taut n).ncard := by
  rw [← Set.ncard_union_eq (irr_disjoint_trueRoot n hn)
      (orbitImage_finite _ _) (orbitImage_finite _ _)]
  apply Set.ncard_le_ncard _ (orbitImage_finite _ _)
  intro S hS
  rcases hS with ⟨φ, ⟨hs, ht, _⟩, rfl⟩ | ⟨φ, ⟨hs, hr⟩, rfl⟩
  · exact ⟨φ, ⟨hs, ht⟩, rfl⟩
  · exact ⟨φ, ⟨hs, trueRoot_taut hr⟩, rfl⟩

private theorem ncard_taut_le_mul_true (n : ℕ) (hn : 1 < n) :
    (orbitSet Taut n).ncard ≤ (Nat.card FullBinary) * (orbitSet IsTrueRoot n).ncard := by
  let family : Set (FullBinary × Set (BinaryFormula ℕ)) :=
    Set.univ ×ˢ orbitSet IsTrueRoot n
  let f (p : FullBinary × Set (BinaryFormula ℕ)) := changeRoot p.1 '' p.2
  have hf : family.Finite := Set.finite_univ.prod (orbitImage_finite _ _)
  calc
    _ ≤ (f '' family).ncard := by
      apply Set.ncard_le_ncard _ (hf.image f)
      rintro _ ⟨φ, ⟨hs, _⟩, rfl⟩
      cases φ with
      | var j =>
        change 1 = n at hs
        omega
      | app op children =>
        let ψ : BinaryFormula ℕ := Formula.app trueOp children
        have hψ : ψ.size = n := hs
        refine ⟨(op, renamingOrbit ψ), ⟨Set.mem_univ _, ψ, ⟨hψ, children, rfl⟩, rfl⟩, ?_⟩
        exact (changeRoot_orbit ψ op).symm
    _ ≤ family.ncard := Set.ncard_image_le hf
    _ = _ := by simp [family, Set.ncard_prod]

private theorem ratio_bound (n : ℕ) (hn : 3 < n) (ht : 0 < (orbitSet Taut n).ncard) :
    ((orbitSet Irr n).ncard : ℝ) / (orbitSet Taut n).ncard ≤
      1 - 1 / (Nat.card FullBinary : ℝ) := by
  let c : ℝ := Nat.card FullBinary
  let i : ℝ := (orbitSet Irr n).ncard
  let r : ℝ := (orbitSet IsTrueRoot n).ncard
  let t : ℝ := (orbitSet Taut n).ncard
  have hc : 0 < c := by dsimp [c]; exact_mod_cast (Nat.card_pos : 0 < Nat.card FullBinary)
  have ht' : 0 < t := by dsimp [t]; exact_mod_cast ht
  have h1 : i + r ≤ t := by dsimp [i, r, t]; exact_mod_cast ncard_irr_add_true_le_taut n hn
  have h2 : t ≤ c * r := by dsimp [t, c, r]; exact_mod_cast ncard_taut_le_mul_true n (by omega)
  have h3 : i / t + r / t ≤ 1 := by rw [← add_div, div_le_one ht']; exact h1
  have h4 : 1 / c ≤ r / t := (div_le_div_iff₀ hc ht').2 (by simpa [mul_comm] using h2)
  change i / t ≤ 1 - 1 / c
  linarith

private def chain : ℕ → BinaryFormula ℕ
  | 0 => Formula.var 0
  | k + 1 => combine trueOp (Formula.var 0) (chain k)

private theorem chain_size (k : ℕ) : (chain k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chain, combine, size_app]
    change 1 + 1 + (chain k).size = _
    rw [ih]
    omega

private theorem counterexample : ¬ (type_of% @main) := by
  classical
  intro H
  have hinj : Function.Injective (fun c : FullBinary =>
      (⟨2, c⟩ : Σ n : ℕ, (Fin n → Bool) → Bool)) := by
    intro a b hab
    exact eq_of_heq (Sigma.mk.inj_iff.1 hab).2
  have h := H FullBinary (fun _ => 2) (fun c => c) (fun _ => by decide) hinj fullBinary_complete
  let bound : ℝ := 1 - 1 / (Nat.card FullBinary : ℝ)
  have hlt : bound < 1 := sub_lt_self _ (one_div_pos.2 (by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card FullBinary)))
  have he := (tendsto_order.1 h).1 bound hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.eventually_inf_principal.1 he)
  let n := 2 * (N + 2) + 1
  have hchain : Taut (chain (N + 2)) := by
    apply trueRoot_taut
    exact ⟨![Formula.var 0, chain (N + 1)], rfl⟩
  have ht : 0 < (orbitSet Taut n).ncard := by
    apply (Set.ncard_pos (orbitImage_finite _ _)).2
    exact ⟨_, chain (N + 2), ⟨chain_size _, hchain⟩, rfl⟩
  exact (not_lt_of_ge (ratio_bound n (by dsimp [n]; omega) ht)) (hN n (by dsimp [n]; omega) ht)

end OMA.S_mo_421707

open OMA.S_mo_421707 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421707.main) := counterexample
