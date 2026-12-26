import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
namespace Overlap

def e (p x : ℕ) : ℚ := if p ∣ x then 1 else 0

lemma exactCount {V : Finset ℕ} {t p : ℕ} (sub : V ⊆ Ioc 0 t)
    (allM : ∀ x ∈ Ioc 0 t, p ∣ x → x ∈ V) :
    ∑ x ∈ V, e p x = ((t / p : ℕ) : ℚ) := by
  have he : V.filter (p ∣ ·) = (Ioc 0 t).filter (p ∣ ·) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨sub h.1,h.2⟩, fun h => ⟨allM x h.1 h.2,h.2⟩⟩
  simp only [e, sum_boole, he, Nat.Ioc_filter_dvd_card_eq_div]

lemma lower {t p : ℕ} (hp : 0 < p) (hpt : p ≤ t) :
    (t : ℚ) * (1 / p) ≤ 2 * ((t / p : ℕ) : ℚ) := by
  have b := (Nat.le_div_iff_mul_le hp).2 (show 1 * p ≤ t by simpa)
  have h := Nat.mul_le_mul_left p b
  have hn : t ≤ 2 * (t / p) * p := by
    have a := Nat.div_add_mod t p
    have c := Nat.mod_lt t hp
    rw [mul_assoc, Nat.mul_comm (t / p) p]
    omega
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  exact_mod_cast hn

lemma cross {V : Finset ℕ} {t p q : ℕ} (sub : V ⊆ Ioc 0 t)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    ∑ x ∈ V, e p x * e q x ≤ (t : ℚ) * (1 / p) * (1 / q) := by
  have b : (∑ x ∈ V, e p x * e q x) ≤ ∑ x ∈ Ioc 0 t, e (p*q) x := by
    refine le_trans (b := ∑ x ∈ V, e (p*q) x) (sum_le_sum ?_) ?_
    · intro x _
      by_cases u : p ∣ x
      · by_cases v : q ∣ x
        · have dv := ((Nat.coprime_primes hp hq).2 hne).mul_dvd_of_dvd_of_dvd u v
          simp [e,u,v,dv]
        · unfold e
          split_ifs <;> norm_num
      · unfold e
        split_ifs <;> norm_num
    · apply sum_le_sum_of_subset_of_nonneg sub
      intros
      unfold e
      split <;> norm_num
  rw [exactCount (Subset.refl _) (fun _ a _ => a)] at b
  apply le_trans b
  have h1 := hp.pos
  have h2 := hq.pos
  rw [mul_assoc, div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self t (p*q)

lemma collect {D V : Finset ℕ} {t : ℕ} (sub : V ⊆ Ioc 0 t)
    (pr : ∀ p ∈ D, Nat.Prime p) :
    (∑ x ∈ V, (∑ p ∈ D, e p x)^2) ≤
    (∑ x ∈ V, ∑ p ∈ D, e p x) + (t : ℚ) * (∑ p ∈ D, (1 : ℚ) / p)^2 := by
  simp only [sq, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := V) (t := D), ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [sum_comm]
  have aux : (∑ x ∈ V, e p x) = ∑ q ∈ D, if q = p then ∑ x ∈ V, e p x else 0 := by
    simp [hp]
  rw [aux, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  by_cases h : p = q
  · subst q
    simp only [↓reduceIte]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply sum_le_sum
    intros
    unfold e
    split <;> norm_num
  · simp only [Ne.symm h, ↓reduceIte, zero_add]
    rw [← mul_assoc]
    exact cross sub (pr _ hq) (pr _ hp) (Ne.symm h)

lemma numeric {S h t v : ℚ} (sp : 32 * v < t) (vp : 0 ≤ v)
    (low : t * h ≤ 2 * S) (cs : S^2 ≤ v * (S + t * h^2)) :
    h < 1 / 8 := by
  by_contra! bad
  have tp : 0 < t := by linarith
  have hp : 0 < h := by linarith
  have st : t ≤ 16 * S := by linarith [mul_le_mul_of_nonneg_left bad tp.le]
  have spos : 0 < S := by linarith
  have b := mul_lt_mul_of_pos_right sp (show 0 < S + t*h^2 by positivity)
  have c := pow_le_pow_left₀ (by positivity) low 2
  nlinarith [mul_le_mul_of_nonneg_right st spos.le]

theorem sparse {D V : Finset ℕ} {t : ℕ} (sub : V ⊆ Ioc 0 t)
    (sp : 32 * V.card < t) (pr : ∀ p ∈ D, Nat.Prime p) (bound : ∀ p ∈ D, p ≤ t)
    (closed : ∀ p ∈ D, ∀ x ∈ Ioc 0 t, p ∣ x → x ∈ V) :
    (∑ p ∈ D, (1 : ℚ) / p) < 1/8 := by
  refine numeric (S := ∑ x ∈ V, ∑ p ∈ D, e p x) (t := t) (v := V.card)
    (by exact_mod_cast sp) (by positivity) ?_ ?_
  · rw [sum_comm (s := V), mul_sum, mul_sum]
    refine sum_le_sum fun p h => ?_
    rw [exactCount sub (closed p h)]
    exact lower (pr p h).pos (bound p h)
  · have cs := sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℚ)) (fun x => ∑ p ∈ D, e p x)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    exact cs.trans (mul_le_mul_of_nonneg_left (collect sub pr) (by positivity))

#print axioms sparse
end Overlap
