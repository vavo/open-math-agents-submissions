import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic

namespace Discount
-- B is A062177 with the leading-bit recurrence from @destroy314's B_leading.
variable (B : ℕ → ℝ)
def Leading : Prop := ∀ k t : ℕ, t ≤ 2^k →
    B (2^k+t) = B (2^k) * ((t+1)*B t)

theorem bad (lead : Leading B) (pos : ∀ n, 0 ≤ B n)
    (two : B 2 = 2) (three : B 3 = 4) (four : B 4 = 12)
    (n : ℕ) (hn : 8 ≤ n) (hm : 4 ∣ n) :
    30 * (B (n-1) + B (n-2)) ≤ 11 * B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let k := Nat.log 2 (n-1)
    have hk : 2 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
    have hp : 2^k ≤ n-1 := Nat.pow_log_le_self _ (by omega)
    have hu : n-1 < 2^k*2 := by rw [←pow_succ];exact Nat.lt_pow_succ_log_self (by decide) _
    have hd : 4 ∣ 2^k := pow_dvd_pow 2 hk
    let t := n-2^k
    have ht : t ≤ 2^k := by unfold t;omega
    have ht4 : 4 ∣ t := Nat.dvd_sub hm hd
    have he : n = 2^k+t := by unfold t;omega
    have htq : 4 ≤ t := by omega
    have aux (r : ℕ) (hr : r ≤ 2) :
        B (n-r) = B (2^k) * (((t-r:ℕ):ℝ)+1) * B (t-r) := by
      rw [show n-r = 2^k+(t-r) by omega,lead k (t-r) (by omega),mul_assoc]
    have bp := pos (2^k)
    rw [aux 1 (by decide),aux 2 (by decide),he,lead k t ht]
    by_cases h4 : t = 4
    · rw [h4];norm_num [two,three,four]; linarith
    have recu := ih t (by omega) (by omega) ht4
    have h1 : (((t-1:ℕ):ℝ)+1) ≤ (t:ℝ)+1 := by gcongr;omega
    have h2 : (((t-2:ℕ):ℝ)+1) ≤ (t:ℝ)+1 := by gcongr;omega
    have z := mul_le_mul_of_nonneg_left recu (show 0 ≤ B (2^k)*((t:ℝ)+1) by positivity)
    have r1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg bp (pos (t-1)))
    have r2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg bp (pos (t-2)))
    linarith only [z,r1,r2]

end Discount
#print axioms Discount.bad

namespace Discount
open Finset

noncomputable section
def c : ℝ := 185/197
def d : ℝ := 197/200
def W (i : ℕ) := (if i < 2 then 1 else c) * d^(i/4)
def edge (p : ℕ × ℕ) : ℝ := if p.1 < 2 ∨ p.2 < 2 then 1 else 0

lemma splitCost (n i j : ℕ) (hn : 5 ≤ n) (he : i+j+1=n) (hf : i%4+j%4 < 4) :
    W i * W j ≤
      (if 4 ∣ n then c*c+c*(1-c)*edge (i,j) else c) * d^((n-1)/4) := by
  have hpos : 0 ≤ d^((n-1)/4) := pow_nonneg (by norm_num [d]) _
  unfold W
  rw [mul_mul_mul_comm, ←pow_add, show i/4+j/4 = (n-1)/4 by omega]
  apply mul_le_mul_of_nonneg_right _ hpos
  simp only [edge]
  split_ifs <;> first | omega | norm_num [c]

def prodAt (g : ℕ → ℝ) (p : ℕ × ℕ) := g p.1 * g p.2

theorem propagate (B u : ℕ → ℝ) (P : ℕ → Finset (ℕ × ℕ))
    (lead : Leading B) (pos : ∀ n, 0 ≤ B n)
    (two : B 2 = 2) (three : B 3 = 4) (four : B 4 = 12)
    (shape : ∀ n, 5 ≤ n → ∀ p ∈ P n, p.1+p.2+1=n ∧ p.1%4+p.2%4 < 4)
    (full : ∀ n, 5 ≤ n → ∑ p ∈ P n, prodAt B p = B n)
    (ends : ∀ n, 8 ≤ n → 4 ∣ n →
      ∑ p ∈ P n, prodAt B p * edge p = 2*(B (n-1)+B (n-2)))
    (nonneg : ∀ n, 0 ≤ u n)
    (base : ∀ n, n < 5 → u n ≤ B n * W n)
    (step : ∀ n, 5 ≤ n → u n ≤ ∑ p ∈ P n, prodAt u p)
    (n : ℕ) : u n ≤ B n * W n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · exact base n hn
    have h := le_of_not_gt hn
    have ce : 0 ≤ c*(1-c) := by norm_num [c]
    have dp : 0 ≤ d^((n-1)/4) := pow_nonneg (by norm_num [d]) _
    let g := fun p : ℕ × ℕ => if 4 ∣ n then c*c+c*(1-c)*edge p else c
    have cost : u n ≤ (∑ p ∈ P n, prodAt B p * g p) * d^((n-1)/4) := by
      rw [sum_mul]
      refine (step n h).trans (sum_le_sum ?_)
      intro p hp
      obtain ⟨he,hf⟩ := shape n h p hp
      have l := ih p.1 (by omega)
      have r := ih p.2 (by omega)
      unfold prodAt
      refine (mul_le_mul l r (nonneg _) ((nonneg _).trans l)).trans ?_
      rw [mul_mul_mul_comm, mul_assoc (B p.1 * B p.2)]
      exact mul_le_mul_of_nonneg_left (splitCost n _ _ h he hf) (mul_nonneg (pos _) (pos _))
    unfold W
    rw [if_neg (by omega : ¬ n < 2)]
    by_cases m : 4 ∣ n
    · have height : 8 ≤ n := by omega
      simp only [g, if_pos m, mul_add, ←mul_assoc, sum_add_distrib] at cost
      have eq (p : ℕ × ℕ) :
          prodAt B p * c * (1-c) * edge p = prodAt B p * edge p * (c*(1-c)) := by ring
      simp_rw [eq, ←sum_mul, ends n height m, full n h] at cost
      rw [show n/4 = (n-1)/4 + 1 by omega, pow_succ]
      refine cost.trans ?_
      rw [show B n * (c * (d^((n-1)/4)*d)) = B n * c * d * d^((n-1)/4) by ring]
      apply mul_le_mul_of_nonneg_right _ dp
      have b := bad B lead pos two three four n height m
      unfold c d
      linarith only [b, pos n]
    · simp only [g, if_neg m, ←sum_mul, full n h] at cost
      rw [show n/4 = (n-1)/4 by omega, ←mul_assoc]
      exact cost

end
end Discount
#print axioms Discount.propagate

namespace Discount

lemma ratio (n : ℕ) (hn : 3 ≤ n) :
    (3.251 : ℝ)^n * W n ≤ (3.24 : ℝ)^n := by
  let m := n / 4
  let r := n % 4
  have div : n = 4*m + r := by unfold m r;omega
  have small : (3.251:ℝ)^r * c ≤ (3.24:ℝ)^r := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by unfold r;omega
    rcases this with e|e|e|e <;> rw [e] <;> norm_num [c]
  have large := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.251^4*d by norm_num [d])
    (show (3.251:ℝ)^4*d ≤ 3.24^4 by norm_num [d]) m
  have w : W n = c*d^m := by simp [W, m, show ¬ n < 2 by omega]
  have cp : 0 ≤ c := by norm_num [c]
  rw [w, div, pow_add, pow_add, pow_mul, pow_mul]
  rw [mul_pow] at large
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul large small (by positivity) (by positivity))

theorem transfer {n : ℕ} (hn : 3 ≤ n) {b u : ℝ}
    (old : 8*b ≤ 3.251^n) (prop : u ≤ b*W n) : 8*u ≤ 3.24^n := by
  have pos : 0 ≤ W n := by
    simp only [W,d,c];split <;> positivity
  exact le_trans (by rw [mul_assoc];gcongr) ((mul_le_mul_of_nonneg_right old pos).trans (ratio n hn))

end Discount
#print axioms Discount.transfer
