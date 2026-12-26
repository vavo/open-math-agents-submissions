import Base
open Finset
namespace OMA.S_oeis_a402170
variable {S : ℕ → ℕ → ℕ} {i n w T : ℕ}

lemma row_inj (a : IsSumArray S) (hi : 0 < i) : Function.Injective (S i) := by
  have h (x y : ℕ) (lt : x < y) : S i y ≠ S i x := by
    have g := (a.2.2 i y hi (by omega)).1.2 0 hi x lt
    rw [a.2.1, a.2.1] at g
    omega
  intro x y e
  rcases lt_trichotomy x y with z|z|z
  · exact (h x y z e.symm).elim
  · exact z
  · exact (h y x z e).elim

lemma earlier (a : IsSumArray S) (hn : 0 < n) (hw : 0 < w)
    (miss : ∀ j ≤ T, S n j ≠ w) {k : ℕ} (kt : k ≤ T) (hk : w < S n k) :
    ∃ i, 0 < i ∧ i < n ∧ ∃ j < k, w + S i j = S i k + S n j := by
  have kp : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, a.1] at hk
    omega
  by_contra! h
  apply hk.not_ge
  apply (a.2.2 n k hn kp).2
  refine ⟨hw, fun i hi j hj => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · rw [a.2.1, a.2.1]
    have := miss j (by omega)
    omega
  · exact h i hp hi j hj

def arc (S : ℕ → ℕ → ℕ) (n w i j k : ℕ) : Prop :=
  j < k ∧ w < S n j ∧ w + S i j = S i k + S n j

lemma donor_inj (a : IsSumArray S) (hi : 0 < i)
    {E : Finset ℕ} {f : ℕ → ℕ} (e : ∀ k ∈ E, arc S n w i (f k) k) :
    Set.InjOn f E := by
  intro x hx y hy h
  have g := (e x hx).2.2
  rw [h] at g
  have := (e y hy).2.2
  exact row_inj a hi (by omega)

lemma positive_cost (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d) :
    D.card * (D.card + 1) ≤ 2 * ∑ d ∈ D, d := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with he|hn
    · simp [he]
    let m := D.max' hn
    have hm : m ∈ D := max'_mem D hn
    have b : D ⊆ Icc 1 m := fun d hd => mem_Icc.mpr ⟨pos d hd,le_max' D d hd⟩
    have c := card_le_card b
    rw [Nat.card_Icc] at c
    have h := ih (D.erase m) (erase_ssubset hm) (fun d hd => pos d (mem_of_mem_erase hd))
    have u := card_erase_add_one hm
    have g := sum_erase_add _ (fun d => d) hm
    rw [← u, Nat.succ_mul, Nat.mul_add, Nat.mul_one]
    omega

end OMA.S_oeis_a402170
