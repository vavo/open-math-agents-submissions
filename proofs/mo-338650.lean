import OMAStatements.S_mo_338650

namespace OMA.P338650
open OMA.S_mo_338650

private theorem one_add_bound {b l : ℕ} (hb : 0 < b) (hl : 0 < l)
    (h : b ^ 3 ≤ 3 ^ l) : (1 + b) ^ 3 ≤ 3 * 3 ^ l := by
  rcases lt_or_ge b 3 with hsmall | hlarge
  · interval_cases b
    · have hp := Nat.pow_le_pow_right (n := 3) (by decide) hl
      norm_num at hp ⊢
      omega
    · have h₂ : 2 ≤ l := by
        by_contra! h₂
        obtain rfl : l = 1 := by omega
        norm_num at h
      have hp := Nat.pow_le_pow_right (n := 3) (by decide) h₂
      norm_num at hp ⊢
      omega
  · exact (show (1 + b) ^ 3 ≤ 3 * b ^ 3 by
      nlinarith [Nat.mul_le_mul_right b hlarge, Nat.mul_le_mul_right (b ^ 2) hlarge]).trans
        (Nat.mul_le_mul_left 3 h)

private theorem add_bound {a b k l : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (hl : 0 < l) (h₁ : a ^ 3 ≤ 3 ^ k) (h₂ : b ^ 3 ≤ 3 ^ l) :
    (a + b) ^ 3 ≤ 3 ^ k * 3 ^ l := by
  wlog hab : a ≤ b generalizing a b k l
  · simpa [add_comm, mul_comm] using this hb ha hl hk h₂ h₁ (by omega)
  rcases eq_or_lt_of_le (show 1 ≤ a by omega) with h | h
  · have hp : 3 ≤ 3 ^ k := by simpa using Nat.pow_le_pow_right (n := 3) (by decide) hk
    simpa [← h] using (one_add_bound hb hl h₂).trans (Nat.mul_le_mul_right (3 ^ l) hp)
  · calc (a + b) ^ 3 ≤ (a * b) ^ 3 :=
          Nat.pow_le_pow_left (by
            nlinarith [Nat.mul_le_mul_left b h, Nat.mul_le_mul_right a (show 2 ≤ b by omega)]) _
      _ ≤ 3 ^ k * 3 ^ l := by rw [mul_pow]; exact Nat.mul_le_mul h₁ h₂

private theorem lower (e : Expr) : 0 < e.eval ∧ 0 < e.ones ∧ e.eval ^ 3 ≤ 3 ^ e.ones := by
  induction e with
  | one => decide
  | add a b ha hb =>
    refine ⟨Nat.add_pos_left ha.1 _, Nat.add_pos_left ha.2.1 _, ?_⟩
    simpa [Expr.eval, Expr.ones, pow_add] using add_bound ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
  | mul a b ha hb =>
    exact ⟨Nat.mul_pos ha.1 hb.1, Nat.add_pos_left ha.2.1 _,
      by simpa [Expr.eval, Expr.ones, mul_pow, pow_add] using Nat.mul_le_mul ha.2.2 hb.2.2⟩

private theorem upper (n : ℕ) (hn : 2 ≤ n) : ∃ e : Expr, e.eval = n ∧ 2 ^ e.ones ≤ n ^ 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let two := Expr.add Expr.one Expr.one
    by_cases h : n < 4
    · interval_cases n
      · exact ⟨two, rfl, by decide⟩
      · exact ⟨Expr.add two Expr.one, rfl, by decide⟩
    · let m := n / 2
      obtain ⟨e, he, hs⟩ := ih m (by dsimp [m]; omega) (by dsimp [m]; omega)
      have hpow : 2 ^ (e.ones + 3) ≤ n ^ 3 := calc
        2 ^ (e.ones + 3) ≤ m ^ 3 * 8 := by
          rw [pow_add]
          exact Nat.mul_le_mul_right 8 hs
        _ = (2 * m) ^ 3 := by ring
        _ ≤ n ^ 3 := Nat.pow_le_pow_left (by dsimp [m]; omega) 3
      let twice := Expr.mul e two
      by_cases hEven : n % 2 = 0
      · refine ⟨twice, ?_, (Nat.pow_le_pow_right (by decide) (show e.ones + 2 ≤ e.ones + 3 by omega)).trans hpow⟩
        change e.eval * 2 = n
        rw [he]
        dsimp [m]
        omega
      · refine ⟨Expr.add twice Expr.one, ?_, hpow⟩
        change e.eval * 2 + 1 = n
        rw [he]
        dsimp [m]
        omega

private theorem log_power {p x : ℝ} {k : ℕ} (hp : 1 < p) (hx : 0 < x) :
    x ^ 3 ≤ p ^ k ↔ 3 * Real.logb p x ≤ (k : ℝ) := by
  rw [← Real.logb_le_logb hp (pow_pos hx _) (pow_pos (by linarith : 0 < p) _),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hp, mul_one]
  norm_num

end OMA.P338650

open OMA.P338650 in
theorem OMA.solution : type_of% @OMA.S_mo_338650.main := by
  refine ⟨fun e => (log_power (by norm_num) (by exact_mod_cast (lower e).1)).1
    (by exact_mod_cast (lower e).2.2), fun n hn => ?_⟩
  obtain ⟨e, he, hb⟩ := upper n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (pow_pos hpos 3)).2
    (show (2 : ℝ) ^ e.ones ≤ (n : ℝ) ^ 3 by exact_mod_cast hb)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hh
  exact ⟨e, he, by simpa using hh⟩
