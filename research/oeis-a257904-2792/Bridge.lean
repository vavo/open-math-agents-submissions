import Complete
import Mathlib.Tactic.Push
import Mathlib.Data.Set.Finite.Range
-- Coverage and assembly adapted from @7fff-zip, reductions/oeis-a257904.R1.lean.
namespace OMA.R_oeis_a257904_R1
open OMA.S_oeis_a257904
lemma a_unbounded (a1 d1 : ℤ) (h0 : 0 ≤ a1) (B : ℤ) : ∃ k : ℕ, B < aSeq a1 d1 k := by
  by_contra hno
  push Not at hno
  have hsub : Set.range (aSeq a1 d1) ⊆ Set.Icc 0 B := by
    rintro _ ⟨n, rfl⟩
    exact ⟨a_nonneg a1 d1 h0 n, hno n⟩
  exact Set.infinite_range_of_injective (a_inj a1 d1) ((Set.finite_Icc 0 B).subset hsub)

/-- If `x ≥ 1` is never a term of a and all of `1, …, x - 1` occur by index `K`, then at every
step `k ≥ K` the candidate `x` is rejected because `x - a(k)` is already a term of d. -/
lemma rejected (a1 d1 : ℤ) (x K : ℕ)
    (hK : ∀ v : ℤ, 1 ≤ v → v ≤ x → ∃ i, i ≤ K ∧ aSeq a1 d1 i = v)
    (hno : ∀ n, aSeq a1 d1 n ≠ (x : ℤ) + 1) (k : ℕ) (hk : K ≤ k) :
    ∃ j, j ≤ k ∧ dSeq a1 d1 j = (x : ℤ) + 1 - aSeq a1 d1 k := by
  by_contra hA
  push Not at hA
  obtain ⟨m, h1, -, -, h4, h5⟩ := step_spec a1 d1 k
  have hm : m ≤ x := by
    apply h5 x
    · intro i hi h
      exact hA i hi (by rw [h]; ring)
    · intro i _ h
      exact hno i (by rw [h]; ring)
  have hne := hno (k + 1)
  rw [h1] at hne
  have hmx : (m : ℤ) ≤ x := by exact_mod_cast hm
  have hle : 1 + (m : ℤ) ≤ x := by
    rcases hmx.lt_or_eq with h | h
    · linarith
    · exfalso
      apply hne
      rw [h]
      ring
  have hm0 := Int.natCast_nonneg m
  obtain ⟨i, hi, hia⟩ := hK (1 + m) (by linarith) hle
  exact h4 i (by omega) hia

/-- Every `x ≥ 1` is a term of a; stated with a common index bound for `1, …, x`. -/
lemma a_surj_aux (a1 d1 : ℤ) (h0 : 0 ≤ a1) (x : ℕ) :
    ∃ K : ℕ, ∀ v : ℤ, 1 ≤ v → v ≤ x → ∃ i, i ≤ K ∧ aSeq a1 d1 i = v := by
  induction x with
  | zero =>
    refine ⟨0, fun v h1 h2 => ?_⟩
    exfalso
    have : v ≤ 0 := by exact_mod_cast h2
    linarith
  | succ x ih =>
    obtain ⟨K, hK⟩ := ih
    have key : ∃ n, aSeq a1 d1 n = (x : ℤ) + 1 := by
      by_contra hno
      push Not at hno
      have hsum : ∀ i, i ≤ K →
          aSeq a1 d1 i ≤ ∑ i ∈ Finset.range (K + 1), |aSeq a1 d1 i| := by
        intro i hi
        have h1 : |aSeq a1 d1 i| ≤ ∑ i ∈ Finset.range (K + 1), |aSeq a1 d1 i| :=
          Finset.single_le_sum (f := fun i => |aSeq a1 d1 i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega))
        exact le_trans (le_abs_self _) h1
      have hsum0 : 0 ≤ ∑ i ∈ Finset.range (K + 1), |aSeq a1 d1 i| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
      have hd0 : d1 ≤ |d1| := le_abs_self d1
      have hd1 : -d1 ≤ |d1| := neg_le_abs d1
      have hd2 : 0 ≤ |d1| := abs_nonneg d1
      have hex := a_unbounded a1 d1 h0
        ((x : ℤ) + 1 + |d1| + ∑ i ∈ Finset.range (K + 1), |aSeq a1 d1 i|)
      classical
      have hk := Nat.find_spec hex
      have hmin : ∀ i, i < Nat.find hex → aSeq a1 d1 i ≤
          (x : ℤ) + 1 + |d1| + ∑ i ∈ Finset.range (K + 1), |aSeq a1 d1 i| :=
        fun i hi => not_lt.1 (Nat.find_min hex hi)
      have hKk : K ≤ Nat.find hex := by
        by_contra hlt
        have := hsum (Nat.find hex) (by omega)
        linarith
      obtain ⟨j, hj, hd⟩ := rejected a1 d1 x K hK hno (Nat.find hex) hKk
      cases j with
      | zero =>
        rw [d_zero] at hd
        linarith
      | succ j =>
        rw [d_succ] at hd
        have h1 := hmin j (by omega)
        have h2 := a_pos a1 d1 j
        have h3 : aSeq a1 d1 (j + 1) ≤ x := by linarith
        obtain ⟨i, hi, hia⟩ := hK _ h2 h3
        have hij : i = j + 1 := a_inj a1 d1 hia
        have h4 := hsum j (by omega)
        linarith
    obtain ⟨n, hn⟩ := key
    refine ⟨max K n, fun v h1 h2 => ?_⟩
    have h2' : v ≤ (x : ℤ) + 1 := by exact_mod_cast h2
    rcases h2'.lt_or_eq with h | h
    · obtain ⟨i, hi, e⟩ := hK v h1 (by linarith)
      exact ⟨i, le_trans hi (le_max_left _ _), e⟩
    · exact ⟨n, le_max_right _ _, by rw [hn, h]⟩

lemma a_surj (a1 d1 : ℤ) (h0 : 0 ≤ a1) (v : ℤ) (hv : 0 < v) : ∃ n, aSeq a1 d1 n = v := by
  obtain ⟨K, hK⟩ := a_surj_aux a1 d1 h0 v.toNat
  obtain ⟨i, -, hi⟩ := hK v (by linarith) (by rw [Int.toNat_of_nonneg (by linarith)])
  exact ⟨i, hi⟩

open Finset in
theorem from_mass
    (gain : ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ H : ℤ, ∃ n m : ℕ,
      H + (m : ℤ)*(m-1) < (m:ℤ) + ∑ z ∈ Mass.jumps a d n, ((m:ℤ) - |z|)) :
∀ a1 d1 : ℤ, 0 ≤ a1 →
    Function.Injective (aSeq a1 d1) ∧ Function.Injective (dSeq a1 d1) ∧
    (a1 = 0 → Set.range (aSeq a1 d1) = {x : ℤ | 0 ≤ x}) ∧
    (0 < a1 → Set.range (aSeq a1 d1) = {x : ℤ | 0 < x}) ∧
    (d1 = 0 → Set.range (dSeq a1 d1) = Set.univ) ∧
    (0 < d1 → Set.range (dSeq a1 d1) = {x : ℤ | x ≠ 0}) := by
  have h1 (a d : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) (v : ℤ) (hv : 0 < v) :=
    Mass.signed (gain a d ha hd) v hv.ne'
  have h2 (a d : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) (v : ℤ) (hv : v < 0) :=
    Mass.signed (gain a d ha hd) v hv.ne
  intro a1 d1 h0
  refine ⟨a_inj a1 d1, d_inj a1 d1, ?_, ?_, ?_, ?_⟩
  · intro ha
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact a_nonneg a1 d1 h0 n
    · intro hv
      rcases hv.lt_or_eq with h | h
      · exact a_surj a1 d1 h0 v h
      · exact ⟨0, by rw [a_zero, ha, h]⟩
  · intro ha
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => rw [a_zero]; exact ha
      | succ n => have := a_pos a1 d1 n; linarith
    · intro hv
      exact a_surj a1 d1 h0 v hv
  · intro hd
    ext v
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    rcases lt_trichotomy v 0 with h | h | h
    · exact h2 a1 d1 h0 (by linarith) v h
    · exact ⟨0, by rw [d_zero, hd, h]⟩
    · exact h1 a1 d1 h0 (by linarith) v h
  · intro hd
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => rw [d_zero]; exact ne_of_gt hd
      | succ n =>
        rw [d_succ]
        intro h
        exact a_fresh a1 d1 n n (le_refl _) (by linarith)
    · intro hv
      rcases lt_or_gt_of_ne hv with h | h
      · exact h2 a1 d1 h0 (le_of_lt hd) v h
      · exact h1 a1 d1 h0 (le_of_lt hd) v h

#print axioms from_mass
end OMA.R_oeis_a257904_R1
