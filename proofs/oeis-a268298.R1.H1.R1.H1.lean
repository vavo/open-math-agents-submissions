import OMAReductions.R_oeis_a268298_R1_H1_R1

-- Credit: @vavo

open Finset OMA.R_oeis_a268298_R1_H1_R1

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

private lemma sumDvd {s : Finset ℕ} {f : ℕ → ℤ} {d : ℤ}
    (h : ∀ i ∈ s, d ∣ f i) : d ∣ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact dvd_add (h _ (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem OMA.solution : OMA.R_oeis_a268298_R1_H1_R1.H1 := by
  intro p U V m hp hu hv hup hvp hm
  have pp := hp.pos
  let f := fun i : ℕ => (-1:ℤ)^(V*p^i-1) *
      ((U*p^(2*m+1-i)).choose (V*p^i-1) : ℤ)
  have small (i : ℕ) (hi : i < m) (hn : i ≠ 0 ∨ V ≠ 1) :
      (p:ℤ)^(m+2) ∣ f i := by
    apply dvd_mul_of_dvd_right
    have hc : p.Coprime (V*p^i-1) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      by_cases h : i = 0
      · subst i
        rw [pow_zero, mul_one] at hd
        have := Nat.le_of_dvd (by omega : 0 < V-1) hd
        omega
      have ht : 0 < V*p^i := Nat.mul_pos hv (Nat.pow_pos pp)
      have hd' : p ∣ V*p^i := dvd_mul_of_dvd_right (dvd_pow_self _ h) _
      have := Nat.dvd_sub hd' hd
      rw [show V*p^i-(V*p^i-1) = 1 by omega] at this
      exact hp.not_dvd_one this
    have h := rowDvd (dvd_mul_of_dvd_right
      (pow_dvd_pow p (show m+2 ≤ 2*m+1-i by omega)) U) (hc.pow_left (m+2))
    exact_mod_cast h
  have first : f 0 ≡ (if V = 1 then 1 else 0) [ZMOD (p:ℤ)^(m+2)] := by
    split
    · subst V
      simp [f,Int.ModEq]
    · exact Int.modEq_zero_iff_dvd.mpr (small 0 hm (Or.inr ‹V ≠ 1›))
  have mid : f m ≡ (U:ℤ)*p^(m+1) [ZMOD (p:ℤ)^(m+2)] := by
    have h := signedLead p (m+1) (U*p^(m+1)) (V*p^m) hp (dvd_mul_left _ _)
      (by have := Nat.pow_le_pow_right pp hm
          rw [pow_one] at this
          nlinarith)
      (by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (p^m) (show V ≤ p by omega)])
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
    simpa only [f, show 2*m+1-m = m+1 by omega, Nat.cast_mul, Nat.cast_pow] using h
  have rest : (p:ℤ)^(m+2) ∣ ∑ i ∈ ((range (2*m+2)).erase 0).erase m, f i := by
    apply sumDvd
    intro i hi
    obtain ⟨ne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hz,hi''⟩ := mem_erase.mp hi'
    by_cases h : i < m
    · exact small i h (Or.inl hz)
    have ht : 0 < p^(2*m+1-i) := Nat.pow_pos pp
    have hpow := Nat.pow_le_pow_right pp (show 2*m+1-i+1 ≤ i by omega)
    rw [pow_succ] at hpow
    have ha : U*p^(2*m+1-i)+2 ≤ V*p^i := by
      nlinarith [Nat.mul_le_mul_right (p^(2*m+1-i)) (show U+2 ≤ p by omega),
        Nat.mul_le_mul_right (p^i) hv]
    simp only [f, Nat.choose_eq_zero_of_lt (by omega : U*p^(2*m+1-i) < V*p^i-1),
      Nat.cast_zero, mul_zero, dvd_zero]
  change (∑ i ∈ range (2*m+2), f i) ≡ _ [ZMOD _]
  rw [← add_sum_erase _ f (show 0 ∈ range (2*m+2) by simp),
    ← add_sum_erase _ f (show m ∈ (range (2*m+2)).erase 0 by simp; omega)]
  simpa only [add_zero] using first.add (mid.add (Int.modEq_zero_iff_dvd.mpr rest))
