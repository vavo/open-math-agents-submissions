import OMAReductions.R_oeis_a328418_R2

open Finset

namespace DenseGrid

private theorem pairs {N : ℕ} (C : Finset (Fin N)) :
    (∑ a : Fin N, ∑ b : Fin N, if a ≠ b ∧ a ∈ C ∧ b ∈ C then 1 else 0 : ℕ) =
      C.card * (C.card - 1) := by
  calc
    _ = ∑ a : Fin N, if a ∈ C then C.card - 1 else 0 := by
      apply sum_congr rfl
      intro a _
      by_cases ha : a ∈ C
      · rw [if_pos ha, ← card_filter]
        have h : univ.filter (fun b => a ≠ b ∧ a ∈ C ∧ b ∈ C) = C.erase a := by
          ext b
          simp [ha, ne_comm]
        rw [h, card_erase_of_mem ha]
      · simp [ha]
    _ = _ := by rw [← sum_filter]; simp

private theorem estimate (N L t : ℕ) (h : 4 * L ^ 2 ≤ N) :
    3 * N * L * t ≤ N ^ 2 + 4 * L ^ 2 * (t * (t - 1)) := by
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.succ_sub_one]
    have h₁ := Nat.mul_le_mul_right (t+1) h
    have h₂ : N * (t+1) ≤ N * L * (t+1) ∨ L = 0 := by
      by_cases hL : L = 0
      · exact Or.inr hL
      exact Or.inl (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
    rcases h₂ with h₂ | rfl
    · nlinarith only [h₁, h₂, sq_nonneg ((N : ℤ) - 2*L*(t+1))]
    · simp

private theorem common {N L : ℕ} (hN : 4 * L ^ 2 < N)
    {α : Type} [Fintype α] (C : α → Finset (Fin N))
    (h : N * Fintype.card α ≤ L * ∑ x, (C x).card) (hα : 0 < Fintype.card α) :
    ∃ a b : Fin N, a ≠ b ∧ Fintype.card α ≤
      2 * L ^ 2 * (univ.filter (fun x => a ∈ C x ∧ b ∈ C x)).card := by
  classical
  let T (a b : Fin N) := univ.filter (fun x => a ≠ b ∧ a ∈ C x ∧ b ∈ C x)
  have he : ∑ x, (C x).card * ((C x).card - 1) = ∑ a, ∑ b, (T a b).card := by
    simp only [T, card_filter, ← pairs]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have hs := sum_le_sum (s := univ) (fun x _ => estimate N L (C x).card hN.le)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, he] at hs
  by_contra! hn
  have : NeZero N := ⟨by omega⟩
  have hu : ∀ a b, 2 * L ^ 2 * (T a b).card < Fintype.card α := by
    intro a b
    by_cases hab : a = b
    · simpa [T, hab] using hα
    simpa [T, hab] using hn a b hab
  have ht := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin N))
    (fun a _ => sum_lt_sum_of_nonempty (univ_nonempty (α := Fin N)) (fun b _ => hu a b))
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
  nlinarith only [hs, ht, Nat.mul_le_mul_left (3*N) h]

end DenseGrid

theorem OMA.solution : OMA.R_oeis_a328418_R2.H2 := by
  intro d hd
  clear hd
  refine ⟨2 ^ d, ?_⟩
  induction d with
  | zero =>
    intro N L hL hN S hS
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < S.card by
      by_contra! h
      simp [show S.card = 0 by omega] at hS)
    refine ⟨u, u, fun i => Fin.elim0 i, fun f _ => ?_⟩
    rwa [Subsingleton.elim f u]
  | succ d ih =>
    intro N L hL hN S hS
    let C (x : Fin d → Fin N) := univ.filter (fun a : Fin N => Fin.cons a x ∈ S)
    have hc : S.card = ∑ x, (C x).card := by
      let e := Fin.consEquiv (fun _ : Fin (d+1) => Fin N)
      have h := Equiv.sum_comp e (fun f => if f ∈ S then 1 else (0 : ℕ))
      rw [Fintype.sum_prod_type, sum_comm] at h
      rw [← card_filter, filter_mem_eq_inter, univ_inter] at h
      simp only [C, card_filter]
      exact h.symm
    rw [pow_succ 2, pow_mul'] at hN
    have hB : 4 * L ^ 2 < N := by
      have hh := Nat.le_self_pow (show 2^d ≠ 0 by positivity) ((4*L)^2)
      nlinarith
    have : NeZero N := ⟨by omega⟩
    obtain ⟨a,b,hab,hT⟩ := DenseGrid.common hB C (by
      simpa [Fintype.card_fun, pow_succ, hc, Nat.mul_comm N] using hS)
      (Fintype.card_pos)
    obtain ⟨u,v,huv,hs⟩ := ih N (2 * L ^ 2) (by positivity)
      (lt_of_le_of_lt (Nat.pow_le_pow_left (by nlinarith) _) hN)
      (univ.filter (fun x => a ∈ C x ∧ b ∈ C x)) (by simpa [Fintype.card_fun] using hT)
    refine ⟨Fin.cons a u, Fin.cons b v, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hab
      | succ i => simpa using huv i
    intro f hf
    have ht := hs (Fin.tail f) (fun i => by simpa [Fin.tail] using hf i.succ)
    simp only [mem_filter, mem_univ, true_and, C] at ht
    have h0 := hf 0
    simp only [Fin.cons_zero] at h0
    rcases h0 with ha | hb
    · simpa [← ha] using ht.1
    · simpa [← hb] using ht.2
