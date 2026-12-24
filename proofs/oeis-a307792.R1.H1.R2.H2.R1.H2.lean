import OMAReductions.R_oeis_a307792_R1_H1_R2_H2_R1

-- Credit: @vavo

private theorem period81 (k d : ℕ) :
    5^(1+k) ∣ 81^d-1 ↔ 5^k ∣ d := by
  have h := Nat.emultiplicity_pow_sub_pow (p:=5) (x:=81) (y:=1)
    (by decide) (by decide) (by decide) (by decide) d
  have e : emultiplicity (5 : ℕ) (81-1) = ↑(1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [one_pow, e] at h
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, h,
    Nat.cast_add, ENat.add_le_add_iff_left (by simp)]

private theorem period (b k a c : ℕ) :
    let idx := fun i : ℕ => 3^(4*i+1)*7^(4*b+1)
    (idx a*(idx a+1) ≡ idx c*(idx c+1) [MOD 5^(k+1)]) ↔ a ≡ c [MOD 5^k] := by
  dsimp only
  rw [Nat.add_comm k 1]
  let f := fun i : ℕ => 3^(4*i+1)*7^(4*b+1)
  have last (i : ℕ) : f i ≡ 1 [MOD 5] := by
    have h := (((show 3^4 ≡ 1 [MOD 5] by decide).pow i).mul
      ((show 7^4 ≡ 1 [MOD 5] by decide).pow b)).mul (show 3^1*7^1 ≡ 1 [MOD 5] by decide)
    simp only [one_pow, one_mul] at h
    convert h using 1
    unfold f
    rw [pow_add, pow_mul, pow_add, pow_mul]
    ring
  have unit (z : ℕ) (hz : z ≡ 1 [MOD 5] ∨ z ≡ 3 [MOD 5]) :
      Nat.Coprime (5^(1+k)) z := by
    have u : Nat.Coprime 5 z := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      rcases hz with h | h <;> rw [show z%5 = _ from h] <;> decide
    exact u.pow_left _
  have step (i j : ℕ) (le : i ≤ j) :
      (f i*(f i+1) ≡ f j*(f j+1) [MOD 5^(1+k)]) ↔ i ≡ j [MOD 5^k] := by
    have eq : f j = f i * 81^(j-i) := by
      unfold f
      rw [show 4*j+1 = (4*i+1) + 4*(j-i) by omega, pow_add, pow_mul]
      ring
    have ge : f i ≤ f j := by
      rw [eq]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have fact : f j*(f j+1) - f i*(f i+1) = (f i * (81^(j-i)-1)) * (f j+f i+1) := by
      rw [Nat.mul_sub, mul_one, ← eq, Nat.sub_mul]
      have e : f j*(f j+f i+1) = f j*(f j+1) + f i*f j := by ring
      have e' : f i*(f j+f i+1) = f i*(f i+1) + f i*f j := by ring
      rw [e, e', Nat.add_sub_add_right]
    have sum := unit (f j+f i+1) (Or.inr (((last j).add (last i)).add (Nat.ModEq.refl 1)))
    rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul ge (Nat.add_le_add_right ge 1)),
      Nat.modEq_iff_dvd' le, fact, sum.dvd_mul_right, (unit _ (.inl (last i))).dvd_mul_left, period81]
  change (f a*(f a+1) ≡ f c*(f c+1) [MOD 5^(1+k)]) ↔ a ≡ c [MOD 5^k]
  rcases le_total a c with h | h
  · exact step a c h
  · exact ⟨fun e => ((step c a h).mp e.symm).symm, fun e => ((step c a h).mpr e.symm).symm⟩

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H2_R1.H2 := by
  intro k B u a ha hu
  let idx := fun i : ℕ => 3^(4*i+1)*7^(4*B+1)
  let f := fun i => idx i * (idx i + 1)
  have period := period B
  have unique (s i j : ℕ) (hi : i < 5^s) (hj : j < 5^s)
      (h : f i ≡ f j [MOD 5^(s+1)]) : i = j :=
    (period s i j |>.mp h).eq_of_lt_of_lt hi hj
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    exact (show 0 = a by omega)
  | succ k ih =>
    let d := 5^k
    have hd : 0 < d := by unfold d; positivity
    have lim : 5^(k+1) = d*5 := by rw [pow_succ]
    have low : f (a%d) ≡ 2*u [MOD 5^(k+1)] := by
      apply ((period k _ a).mpr (Nat.mod_modEq a d)).trans
      apply hu.of_dvd
      rw [pow_succ 5 (k+1)]
      exact Nat.dvd_mul_right _ 5
    have prev := ih (a%d) (Nat.mod_lt a hd) low
    have hq : a/d < 5 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [lim, mul_comm] at ha; exact ha)
    have eq := Nat.mod_add_div a d
    dsimp only at prev ⊢
    rw [prev, Finset.sum_eq_single (a/d)]
    · change (if f (a%d + d*(a/d)) ≡ 2*u [MOD 5^(k+2)] then a%d + d*(a/d) else 0) = a
      rw [eq, if_pos hu]
    · intro b hb ne
      apply if_neg
      intro e
      have bound : a%d + d*b < 5^(k+1) := by
        rw [lim]
        have h := Nat.mul_le_mul_left d (show b+1 ≤ 5 from Finset.mem_range.mp hb)
        rw [Nat.mul_succ] at h
        have := Nat.mod_lt a hd
        omega
      have he := unique (k+1) _ a bound ha (e.trans hu.symm)
      exact ne (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (he.trans eq.symm)))
    · exact fun hn => (hn (Finset.mem_range.mpr hq)).elim
