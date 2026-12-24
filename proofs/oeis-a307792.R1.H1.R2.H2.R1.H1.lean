import OMAReductions.R_oeis_a307792_R1_H1_R2_H2_R1

-- Credit: @vavo

private def hasEven : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, v => decide (v ≠ 0) && (decide (2 ∣ v % 10) || hasEven k (v/10))

private theorem sound (k v : ℕ) (h : hasEven k v = true) :
    2 ∣ (Nat.digits 10 v).prod := by
  induction k generalizing v with
  | zero => simp [hasEven] at h
  | succ k ih =>
    simp only [hasEven, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h.1, List.prod_cons]
    exact h.2.elim (fun hd => dvd_mul_of_dvd_left hd _) (fun ht => dvd_mul_of_dvd_right (ih _ ht) _)

private def valid (a b : ℕ) : Bool :=
  let n := 3^(4*a+1)*7^(4*b+1)
  decide (¬ 2 ∣ n) && hasEven 15 (n*(n+1)/2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 128).all (fun a =>
    (List.range 128).all (valid a)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H2_R1.H1 := by
  intro a b ha hb n he
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked a
    (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1 (dvd_trans (sound 15 _ h.2) (dvd_of_eq he))
