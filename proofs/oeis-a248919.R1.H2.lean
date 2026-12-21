import OMAReductions.R_oeis_a248919_R1

/- Appending t threes multiplies 3n+1 by 10^t. Choose a common period
modulo three times the product of the short extensions of 1. -/
namespace DecimalForms
def append (n t : ℕ) := n * 10^t + (10^t - 1) / 3

lemma transform (n t : ℕ) : 3 * append n t + 1 = (3*n+1) * 10^t := by
  have h : 10^t ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow t
  have hp : 1 ≤ 10^t := Nat.one_le_pow _ _ (by decide)
  have hd := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hp).mp h.symm)
  unfold append
  rw [add_mul, one_mul, mul_assoc]
  omega

lemma concat (n i j : ℕ) : append (append n i) j = append n (i+j) := by
  have h := transform n (i+j)
  rw [pow_add, ← mul_assoc, ← transform, ← transform] at h
  omega

lemma cop (t : ℕ) : Nat.Coprime 10 (append 1 t) := by
  cases t with
  | zero => decide
  | succ t =>
    have h : 10 ∣ 3 * append 1 (t+1) + 1 := by
      rw [transform, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    apply Nat.Coprime.of_dvd_left h
    rw [mul_comm 3, Nat.coprime_mul_left_add_left]; simp

lemma forms (M i x : ℕ) :
    M * 10^i * x + append 1 i = append (M*x+1) i := by
  unfold append
  ring

lemma period (M i : ℕ) (hm : Nat.Coprime 10 (3*M)) :
    ∃ k, append 1 (Nat.totient (3*M) * i) = 1 + M*k := by
  have h := (Nat.ModEq.pow_totient hm).pow i
  rw [one_pow, ← pow_mul] at h
  have h1 : 1 ≤ 10^(Nat.totient (3*M)*i) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' h1).mp h.symm
  have he := transform 1 (Nat.totient (3*M)*i)
  refine ⟨4*k, ?_⟩
  rw [mul_assoc] at hk
  rw [show M * (4*k) = 4*(M*k) by ring]
  omega

lemma avoid (M q : ℕ) (hq : q.Prime) (hm : 3 ∣ M) (hn : ¬ q ∣ M) :
    ∃ x : ℕ, ∀ t : ℕ, ¬ q ∣ append (M*x+1) t := by
  have : Fact q.Prime := ⟨hq⟩
  have hM : (M : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff M q).mp hn
  have h3 : (3 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 3 := fun d => hn (dvd_trans d hm)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 q).mp h
  let x : ZMod q := -4 / (3*M)
  refine ⟨x.val, fun t hd => ?_⟩
  have e := congrArg (fun a : ℕ => (a : ZMod q)) (transform (M*x.val+1) t)
  push_cast at e
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at e
  rw [ZMod.natCast_zmod_val] at e
  have hx : 3 * ((M : ZMod q) * x + 1) + 1 = 0 := by
    dsimp [x]
    field_simp
    ring
  rw [hx] at e
  simp at e

lemma larger (n t : ℕ) (ht : 0 < t) : n < append n t := by
  have he := transform n t
  have hp : 1 < 10^t := one_lt_pow₀ (by decide) ht.ne'
  nlinarith

lemma short (M y t : ℕ) (hm : 0 < M) (hy : 0 < y) (ht : 0 < t) (hd : append 1 t ∣ M) :
    ¬ (append (M*y+1) t).Prime := by
  rw [← forms]
  intro hp
  have h := (Nat.dvd_prime hp).mp (show append 1 t ∣ M*10^t*y+append 1 t from
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) (dvd_refl _))
  have hl := larger 1 t ht
  rcases h with h | h
  · omega
  · have he : M*10^t*y = 0 := by omega
    simp [hy.ne'] at he
    exact hm.ne' he

end DecimalForms

open DecimalForms in
theorem OMA.solution : OMA.R_oeis_a248919_R1.H2 := by
  intro B K
  let M := 3 * ∏ t ∈ Finset.range (B+1), DecimalForms.append 1 t
  have hM : 0 < M := by
    refine Nat.mul_pos (by decide) (Finset.prod_pos fun t _ => ?_)
    unfold DecimalForms.append
    positivity
  have hcop : Nat.Coprime 10 (3*M) := by
    unfold M
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
    exact ⟨by decide, by decide, fun i _ => cop i⟩
  let D := Nat.totient (3*M)
  have hD : 0 < D := Nat.totient_pos.mpr (by positivity)
  let e := fun i : ℕ => D * ((B+1)*i)
  let a := fun i => M * 10^e i
  let b := fun i => DecimalForms.append 1 (e i)
  have gap (i j : ℕ) (h : i < j) : B < e j - e i := by
    have hg : e i + D*(B+1) ≤ e j := by
      simpa [e, mul_add] using Nat.mul_le_mul_left D (Nat.mul_le_mul_left (B+1) h)
    have hh := Nat.mul_le_mul_right (B+1) hD
    omega
  refine ⟨a,b,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i _
    unfold a b DecimalForms.append
    constructor <;> positivity
  · intro i j hij _ he
    have hlt : e i < e j := by have := gap i j hij; omega
    have hpow : (10:ℕ)^e i < 10^e j := pow_lt_pow_right₀ (by decide) hlt
    have eq := Nat.eq_of_mul_eq_mul_left hM (show M*(10^e i*b j) = M*(10^e j*b i) by
      simpa [a, mul_assoc] using he)
    have hh := congrArg (fun z => 10^e i * z) (transform 1 (e j))
    have kk := congrArg (fun z => 10^e j * z) (transform 1 (e i))
    unfold b at eq
    dsimp at hh kk
    nlinarith
  · intro q hq
    by_cases h : q ∣ M
    · refine ⟨0,fun i _ hd => ?_⟩
      simp only [mul_zero, zero_add] at hd
      obtain ⟨k,hk⟩ := period M ((B+1)*i) hcop
      change q ∣ DecimalForms.append 1 (D*((B+1)*i)) at hd
      rw [hk] at hd
      exact hq.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h k)).mpr hd)
    · obtain ⟨x,hx⟩ := avoid M q hq (dvd_mul_right _ _) h
      refine ⟨x, fun i _ => ?_⟩
      simpa only [a,b,forms] using hx (e i)
  · intro x i j _ hij _
    have hg := gap i j hij
    refine ⟨e j - e i,hg,?_⟩
    change DecimalForms.append (a i*x+b i) (e j-e i) = a j*x+b j
    unfold a b
    rw [forms, forms, concat, Nat.add_sub_of_le (by omega)]
  · intro x i t hx _ ht hb
    change ¬ (DecimalForms.append (a i*x+b i) t).Prime
    obtain ⟨k,hk⟩ := period M ((B+1)*i) hcop
    have he : a i*x+b i = M*(10^e i*x+k)+1 := by
      change M*10^e i*x+DecimalForms.append 1 (D*((B+1)*i)) = _
      rw [hk]
      ring
    rw [he]
    apply short M _ t hM (by positivity) ht
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))) _
