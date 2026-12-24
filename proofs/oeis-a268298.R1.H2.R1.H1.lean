import OMAReductions.R_oeis_a268298_R1_H2_R1

-- Credit: @vavo

open Finset OMA.R_oeis_a268298_R1_H2_R1

private lemma rowDvd {n k d : ℕ} (hn : d ∣ n) (hc : d.Coprime k) :
    d ∣ n.choose k := by
  apply hc.dvd_of_dvd_mul_right
  cases k with
  | zero => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hn _

private lemma sumDvd {s : Finset ℕ} {f : ℕ → ℕ} {d : ℕ}
    (h : ∀ i ∈ s, d ∣ f i) : d ∣ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact dvd_add (h _ (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem OMA.solution : OMA.R_oeis_a268298_R1_H2_R1.H1 := by
  intro p B r m hp hb hB hbp hr hm
  have pp := hp.pos
  have po := hp.odd_of_ne_two (by omega)
  have gap : B+2 ≤ p := by
    obtain ⟨a,ha⟩ := hb
    obtain ⟨b,hb'⟩ := po
    omega
  have mem : r-m ∈ Icc 1 r := mem_Icc.mpr ⟨by omega,by omega⟩
  rw [← add_sum_erase _ _ mem]
  have lead := leading p m (B*p^m) (p^(r-m)) hp (dvd_mul_left _ _) po.pow
    (one_lt_pow₀ hp.one_lt (by omega)) (Nat.pow_le_pow_right pp (by omega))
    (dvd_pow_self _ (by omega))
  rw [show r-(r-m) = m by omega]
  apply Nat.ModEq.trans (lead.add_right _)
  apply Nat.ModEq.trans _ (show B*p^m+0 ≡ B*p^m [MOD p^(m+1)] by simp [Nat.ModEq])
  apply Nat.ModEq.add_left
  rw [Nat.modEq_zero_iff_dvd]
  apply sumDvd
  intro i hi
  obtain ⟨ne,hi'⟩ := mem_erase.mp hi
  obtain ⟨il,iu⟩ := mem_Icc.mp hi'
  by_cases h : i < r-m
  · apply rowDvd (dvd_mul_of_dvd_right (pow_dvd_pow p (show m+1 ≤ r-i by omega)) B)
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have ht : 1 ≤ p^i := Nat.pow_pos pp
    have := Nat.dvd_sub (dvd_pow_self p (show i ≠ 0 by omega)) hd
    rw [show p^i-(p^i-1) = 1 by omega] at this
    exact hp.not_dvd_one this
  · have hpow := Nat.pow_le_pow_right pp (show r-i+1 ≤ i by omega)
    rw [pow_succ] at hpow
    have ht : 0 < p^(r-i) := Nat.pow_pos pp
    have ha : B*p^(r-i)+2 ≤ p^i := by nlinarith [Nat.mul_le_mul_right (p^(r-i)) gap]
    rw [Nat.choose_eq_zero_of_lt (by omega : B*p^(r-i) < p^i-1)]
    exact dvd_zero _
