import Mathlib.Data.Nat.PrimeFin
import Count
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
open Finset
namespace OMA.S_mse_1022617

lemma first_value (i : ℕ) :
    val (row 1) i = Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i := by
  rw [advance 0]
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i)
  have e (j : ℕ) : row 0 j = some (Nat.nth Nat.Prime j) := rfl
  unfold val
  rw [pick (e i) (e (i+1)) (by omega) h.le (by intros;omega)]
  rfl

lemma count_base (N T : ℕ) :
    (high (row 1) N T).card*T ≤ Nat.nth Nat.Prime N := by
  have h : (∑ i ∈ range N, val (row 1) i) + Nat.nth Nat.Prime 0 = Nat.nth Nat.Prime N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,first_value]
      have : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)
      omega
  calc
    _ = ∑ _i ∈ high (row 1) N T, T := by simp
    _ ≤ ∑ i ∈ high (row 1) N T, val (row 1) i :=
      sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
    _ ≤ ∑ i ∈ range N, val (row 1) i := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := by omega

theorem sparse (r k : ℕ) : ∃ d : ℕ, ∀ M N : ℕ, 3 ≤ M → M^d ≤ N →
    Nat.nth Nat.Prime N ≤ M*N →
    ((high (row (r+1)) N (M^d)).card+1)*M^k ≤ N := by
  induction r generalizing k with
  | zero =>
    refine ⟨k+2,?_⟩
    intro M N m n p
    have u := (count_base N (M^(k+2))).trans p
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M^2 by positivity)
    rw [Nat.mul_assoc, ← pow_add,Nat.add_mul,one_mul]
    have v : M*N+N ≤ N*M^2 := by nlinarith [Nat.mul_le_mul_left N (show M+1 ≤ M^2 by nlinarith)]
    exact (Nat.add_le_add u n).trans v
  | succ r ih =>
    obtain ⟨u,low⟩ := ih (k+1)
    obtain ⟨d,top⟩ := ih (k+u+1)
    refine ⟨max u d,?_⟩
    intro M N m n p
    have lo := low M N m ((Nat.pow_le_pow_right (by omega) (le_max_left u d)).trans n) p
    have hi := top M N m ((Nat.pow_le_pow_right (by omega) (le_max_right u d)).trans n) p
    have b := budget (row (r+1)) N (M^u) (M^(max u d))
    have sub : high (row (r+1)) N (M^(max u d)) ⊆ high (row (r+1)) N (M^d) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, lt_of_le_of_lt (Nat.pow_le_pow_right (show 0 < M by omega) (le_max_right u d)) (mem_filter.mp h).2⟩
    have pp : 0 < M^u := by positivity
    have v := Nat.mul_le_mul (Nat.add_le_add_right (card_le_card sub) 1)
      (show M^u+1 ≤ 2*M^u by omega)
    rw [advance (r+1)]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M by omega)
    rw [Nat.mul_assoc,←pow_succ]
    have upper := Nat.mul_le_mul_right (M^(k+1)) (Nat.add_le_add_right
      (b.trans (Nat.add_le_add_left v _)) 1)
    refine upper.trans ?_
    rw [pow_add M (k+u),pow_add M k u] at hi
    rw [pow_succ] at lo ⊢
    nlinarith only [lo,hi,Nat.mul_le_mul_left N m]

#print axioms sparse
end OMA.S_mse_1022617
