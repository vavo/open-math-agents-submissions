import Support

/- Uses Draconna's R2. The checked copy exposes its private lemmas.
   Allow arbitrary smooth even coindices and count actual times, not just primes. -/
namespace OMA.R_oeis_a348846_R2
open OMA.S_oeis_a348846

def External (p i : ℕ) : Prop :=
  ∃ q t : ℕ, q.Prime ∧ 1 < t ∧ t < q ∧ t % 2 = 0 ∧
    greatestPrimeFactor t = p ∧ i = q * t

theorem external_range {p i n : ℕ} (hp : p.Prime) (odd : p%2=1)
    (early : i < n) (ext : External p i)
    (tag : greatestPrimeFactor n=p) (fixed : a n=n) :
    2 ≤ i ∧ targetAt i ∈ (Finset.Icc 2 n).filter (fun m => greatestPrimeFactor m = p) ∧
      recordedAt i (targetAt i) = none := by
  classical
  obtain ⟨q,t,hq,ht,tq,par,tp,rfl⟩ := ext
  have qt : t < q * t := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (by omega : 0 < t)
  have qOdd : q%2=1 := hq.eq_two_or_odd.resolve_left (by omega)
  have valI := even_multiples_below_square hq qOdd (by omega) tq par
  have notPrime : ¬(q*t).Prime := by
    intro prime
    have := (prime.dvd_iff_eq (by omega : t ≠ 1)).mp (dvd_mul_left t q)
    omega
  have notPower : ¬∃ e : ℕ, a (q*t) = 2^e := by
    rintro ⟨e, eq⟩
    have d : p ∣ t := tp ▸ gpf_dvd t
    rw [valI] at eq
    rw [eq] at d
    exact odd_prime_does_not_divide_two hp odd (hp.dvd_of_dvd_pow d)
  have empty : recordedAt (q*t) n = none :=
    record_empty_of_other (by omega) (fixed_is_empty_earlier (by omega) early.le fixed)
  let S := {m : ℕ | t < m ∧ p ∣ m ∧ greatestPrimeFactor m ≤ p ∧ recordedAt (q*t) m = none}
  have teq : targetAt (q*t) = sInf S := by
    unfold targetAt chosenIndex
    rw [if_neg notPrime, if_neg notPower, valI, tp]
  have nS : n ∈ S := ⟨by omega, tag ▸ gpf_dvd n, tag.le, empty⟩
  have ts : targetAt (q*t) ∈ S := teq.symm ▸ Nat.sInf_mem ⟨n,nS⟩
  obtain ⟨low, dvd, up, openCol⟩ := ts
  refine ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
    teq ▸ Nat.sInf_le nS⟩, le_antisymm up (gpf_upper hp dvd (by omega))⟩, openCol⟩

theorem external_budget {p n : ℕ} (hp : p.Prime) (odd : p%2=1)
    (tag : greatestPrimeFactor n=p) (fixed : a n=n)
    (I : Finset ℕ) (hi : ∀ i ∈ I, i < n ∧ External p i) :
    I.card ≤ ((Finset.Icc 2 n).filter (fun m => greatestPrimeFactor m = p)).card := by
  have hits := fun i h => external_range hp odd (hi i h).1 (hi i h).2 tag fixed
  have sep (i j : ℕ) (u : i ∈ I) (v : j ∈ I) (lt : i < j) : targetAt i ≠ targetAt j := by
    intro eq
    have occ := ever_occupied lt (occupied_after_hit (hits i u).1)
    rw [eq] at occ
    exact occ (empty_before_record (hits j v).2.2)
  refine Finset.card_le_card_of_injOn targetAt (fun i h => (hits i h).2.1) ?_
  intro i hi j hj he
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (sep i j hi hj lt he).elim
  · exact eq
  · exact (sep j i hj hi gt he.symm).elim
#print axioms external_budget
end OMA.R_oeis_a348846_R2
