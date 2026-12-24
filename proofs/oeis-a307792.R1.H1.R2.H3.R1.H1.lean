import OMAReductions.R_oeis_a307792_R1_H1_R2_H3_R1

-- Credit: @vavo

private theorem period81 (k d : ℕ) :
    2*10^(k+3) ∣ 81^d-1 ↔ 25*10^k ∣ d := by
  have two : 2^(4+k) ∣ 81^d-1 ↔ 2^k ∣ d := by
    have h := Int.two_pow_sub_pow' (x:=81) (y:=1) d (by decide) (by decide)
    have e : emultiplicity (2 : ℤ) (81-1) = ↑(4 : ℕ) :=
      emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have ed := Int.natCast_emultiplicity 2 d
    push_cast at ed
    rw [one_pow, e, ed] at h
    push_cast at h
    have pos : 1 ≤ 81^d := Nat.one_le_pow d 81 (by decide)
    rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
      ← Int.natCast_emultiplicity 2 (81^d-1), Nat.cast_sub pos]
    push_cast
    rw [h, ENat.add_le_add_iff_left (by simp)]
  have five : 5^(1+(2+k)) ∣ 81^d-1 ↔ 5^(2+k) ∣ d := by
    have h := Nat.emultiplicity_pow_sub_pow (p:=5) (x:=81) (y:=1)
      (by decide) (by decide) (by decide) (by decide) d
    have e : emultiplicity (5 : ℕ) (81-1) = ↑(1 : ℕ) :=
      emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    rw [one_pow, e] at h
    rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, h,
      Nat.cast_add, ENat.add_le_add_iff_left (by simp)]
  have split (i j z : ℕ) : 2^i*5^j ∣ z ↔ 2^i ∣ z ∧ 5^j ∣ z :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => (((show Nat.Coprime 2 5 by decide).pow_left i).pow_right j).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [show 2*10^(k+3) = 2^(4+k)*5^(1+(2+k)) by
        rw [show (10:ℕ) = 2*5 by decide, mul_pow]; ring,
      show 25*10^k = 2^k*5^(2+k) by rw [show (10:ℕ) = 2*5 by decide, mul_pow]; ring,
      split, split, two, five]

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H3_R1.H1 := by
  intro k b a c
  let f := fun i : ℕ => 3^(4*i+3)*7^(4*b+3)
  have last (i : ℕ) : f i ≡ 1 [MOD 10] := by
    have h := (((show 3^4 ≡ 1 [MOD 10] by decide).pow i).mul
      ((show 7^4 ≡ 1 [MOD 10] by decide).pow b)).mul (show 3^3*7^3 ≡ 1 [MOD 10] by decide)
    simp only [one_pow, one_mul] at h
    convert h using 1
    unfold f
    rw [pow_add, pow_mul, pow_add, pow_mul]
    ring
  have unit (z : ℕ) (hz : z ≡ 1 [MOD 10] ∨ z ≡ 3 [MOD 10]) :
      Nat.Coprime (2*10^(k+3)) z := by
    have u : Nat.Coprime 10 z := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      rcases hz with h | h <;> rw [show z%10 = _ from h] <;> decide
    exact (u.of_dvd_left (by decide : 2 ∣ 10)).mul_left (u.pow_left _)
  have step (i j : ℕ) (le : i ≤ j) :
      (f i*(f i+1) ≡ f j*(f j+1) [MOD 2*10^(k+3)]) ↔ i ≡ j [MOD 25*10^k] := by
    have eq : f j = f i * 81^(j-i) := by
      unfold f
      rw [show 4*j+3 = (4*i+3) + 4*(j-i) by omega, pow_add, pow_mul]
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
  change (f a*(f a+1) ≡ f c*(f c+1) [MOD 2*10^(k+3)]) ↔ a ≡ c [MOD 25*10^k]
  rcases le_total a c with h | h
  · exact step a c h
  · exact ⟨fun e => ((step c a h).mp e.symm).symm, fun e => ((step c a h).mpr e.symm).symm⟩
