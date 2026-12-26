import Mathlib.Tactic.Ring
import Mathlib.Data.Finite.Set
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.ToFinsupp
import Mathlib.Tactic.Linarith
namespace OMA.S_oeis_a257904

/-- History of pairs (a(k), d(k)), newest first, after n steps of the algorithm. -/
noncomputable def hist (a1 d1 : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [(a1, d1)]
  | n + 1 =>
    let l := hist a1 d1 n
    let a := (l.headD (a1, d1)).1
    let m := sInf {m : ℕ | (-a + 1 + (m : ℤ)) ∉ l.map Prod.snd ∧
      (a + (-a + 1 + (m : ℤ))) ∉ l.map Prod.fst}
    let h : ℤ := -a + 1 + (m : ℤ)
    (a + h, h) :: l

/-- a(n+1). -/
noncomputable def aSeq (a1 d1 : ℤ) (n : ℕ) : ℤ := ((hist a1 d1 n).headD (a1, d1)).1

/-- d(n+1). -/
noncomputable def dSeq (a1 d1 : ℤ) (n : ℕ) : ℤ := ((hist a1 d1 n).headD (a1, d1)).2

end OMA.S_oeis_a257904
-- Injectivity and step properties from @7fff-zip, reductions/oeis-a257904.R1.lean

namespace OMA.R_oeis_a257904_R1
open OMA.S_oeis_a257904

lemma hist_succ (a1 d1 : ℤ) (n : ℕ) :
    hist a1 d1 (n + 1) =
      (aSeq a1 d1 (n + 1), dSeq a1 d1 (n + 1)) :: hist a1 d1 n := by
  simp [aSeq, dSeq, hist]

lemma mem_fst (a1 d1 : ℤ) (n : ℕ) (x : ℤ) :
    x ∈ (hist a1 d1 n).map Prod.fst ↔ ∃ i, i ≤ n ∧ aSeq a1 d1 i = x := by
  induction n with
  | zero => simp [hist, aSeq, eq_comm]
  | succ n ih =>
    rw [hist_succ, List.map_cons, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_refl _, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (n + 1) with h1 | h1
      · exact Or.inr ⟨i, by omega, h⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inl h.symm

lemma mem_snd (a1 d1 : ℤ) (n : ℕ) (x : ℤ) :
    x ∈ (hist a1 d1 n).map Prod.snd ↔ ∃ i, i ≤ n ∧ dSeq a1 d1 i = x := by
  induction n with
  | zero => simp [hist, dSeq, eq_comm]
  | succ n ih =>
    rw [hist_succ, List.map_cons, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_refl _, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (n + 1) with h1 | h1
      · exact Or.inr ⟨i, by omega, h⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inl h.symm

/-- Step `n` of the algorithm: the new value is `1 + m` for the least admissible offset `m`. -/
lemma step_spec (a1 d1 : ℤ) (n : ℕ) :
    ∃ m : ℕ, aSeq a1 d1 (n + 1) = 1 + (m : ℤ) ∧
      dSeq a1 d1 (n + 1) = 1 + (m : ℤ) - aSeq a1 d1 n ∧
      (∀ i, i ≤ n → dSeq a1 d1 i ≠ 1 + (m : ℤ) - aSeq a1 d1 n) ∧
      (∀ i, i ≤ n → aSeq a1 d1 i ≠ 1 + (m : ℤ)) ∧
      ∀ m' : ℕ, (∀ i, i ≤ n → dSeq a1 d1 i ≠ 1 + (m' : ℤ) - aSeq a1 d1 n) →
        (∀ i, i ≤ n → aSeq a1 d1 i ≠ 1 + (m' : ℤ)) → m ≤ m' := by
  set l := hist a1 d1 n with hl
  set a := aSeq a1 d1 n with ha
  set S : Set ℕ := {m : ℕ | (-a + 1 + (m : ℤ)) ∉ l.map Prod.snd ∧
      (a + (-a + 1 + (m : ℤ))) ∉ l.map Prod.fst} with hS
  have hne : S.Nonempty := by
    have hfin : (Sᶜ).Finite := by
      have h1 : {m : ℕ | (-a + 1 + (m : ℤ)) ∈ l.map Prod.snd}.Finite := by
        apply Set.Finite.preimage _ (List.finite_toSet (l.map Prod.snd))
        intro x _ y _ hxy
        simpa using hxy
      have h2 : {m : ℕ | (a + (-a + 1 + (m : ℤ))) ∈ l.map Prod.fst}.Finite := by
        apply Set.Finite.preimage _ (List.finite_toSet (l.map Prod.fst))
        intro x _ y _ hxy
        simpa using hxy
      apply (h1.union h2).subset
      intro m hm
      simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hm
      exact hm
    exact hfin.infinite_compl.nonempty.imp (fun m hm => by simpa using hm)
  have hmem := Nat.sInf_mem hne
  refine ⟨sInf S, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [aSeq, hist, List.headD_cons]
    rw [← hl]
    show (l.headD (a1, d1)).1 + (-(l.headD (a1, d1)).1 + 1 + ((sInf S : ℕ) : ℤ)) = _
    ring
  · simp only [dSeq, hist, List.headD_cons]
    rw [← hl]
    show (-(l.headD (a1, d1)).1 + 1 + ((sInf S : ℕ) : ℤ)) = _
    rw [ha]
    simp only [aSeq]
    ring
  · intro i hi h
    apply hmem.1
    rw [hl, mem_snd]
    exact ⟨i, hi, by rw [h]; ring⟩
  · intro i hi h
    apply hmem.2
    rw [hl, mem_fst]
    exact ⟨i, hi, by rw [h]; ring⟩
  · intro m' h1 h2
    apply Nat.sInf_le
    refine ⟨?_, ?_⟩
    · rw [hl, mem_snd]
      rintro ⟨i, hi, h⟩
      exact h1 i hi (by rw [h]; ring)
    · rw [hl, mem_fst]
      rintro ⟨i, hi, h⟩
      exact h2 i hi (by rw [h]; ring)

lemma a_zero (a1 d1 : ℤ) : aSeq a1 d1 0 = a1 := by
  simp [aSeq, hist]

lemma d_zero (a1 d1 : ℤ) : dSeq a1 d1 0 = d1 := by
  simp [dSeq, hist]

lemma a_pos (a1 d1 : ℤ) (n : ℕ) : 1 ≤ aSeq a1 d1 (n + 1) := by
  obtain ⟨m, h, -⟩ := step_spec a1 d1 n
  rw [h]
  have := Int.natCast_nonneg m
  linarith

lemma a_fresh (a1 d1 : ℤ) (n i : ℕ) (hi : i ≤ n) : aSeq a1 d1 i ≠ aSeq a1 d1 (n + 1) := by
  obtain ⟨m, h, -, -, h4, -⟩ := step_spec a1 d1 n
  rw [h]
  exact h4 i hi

lemma d_fresh (a1 d1 : ℤ) (n i : ℕ) (hi : i ≤ n) : dSeq a1 d1 i ≠ dSeq a1 d1 (n + 1) := by
  obtain ⟨m, -, h2, h3, -⟩ := step_spec a1 d1 n
  rw [h2]
  exact h3 i hi

lemma d_succ (a1 d1 : ℤ) (n : ℕ) :
    dSeq a1 d1 (n + 1) = aSeq a1 d1 (n + 1) - aSeq a1 d1 n := by
  obtain ⟨m, h1, h2, -⟩ := step_spec a1 d1 n
  rw [h1, h2]

lemma inj_of_fresh (f : ℕ → ℤ) (h : ∀ n i : ℕ, i ≤ n → f i ≠ f (n + 1)) :
    Function.Injective f := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact h j' i (by omega) hij
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact h i' j (by omega) hij.symm

lemma a_inj (a1 d1 : ℤ) : Function.Injective (aSeq a1 d1) :=
  inj_of_fresh _ (a_fresh a1 d1)

lemma d_inj (a1 d1 : ℤ) : Function.Injective (dSeq a1 d1) :=
  inj_of_fresh _ (d_fresh a1 d1)

lemma a_nonneg (a1 d1 : ℤ) (h0 : 0 ≤ a1) (n : ℕ) : 0 ≤ aSeq a1 d1 n := by
  cases n with
  | zero => rw [a_zero]; exact h0
  | succ n => have := a_pos a1 d1 n; linarith

end OMA.R_oeis_a257904_R1
