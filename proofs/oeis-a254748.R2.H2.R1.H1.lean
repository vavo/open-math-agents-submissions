import OMAReductions.R_oeis_a254748_R2_H2_R1

-- Credit: @vavo

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a254748_R2_H2_R1.H1 := by
  intro n perfect odd card
  have pos : 0 < n := lt_trans Nat.zero_lt_one perfect.1
  let e := n.primeFactors.orderIsoOfFin card
  let p := fun i : Fin 3 => (e i).val
  let a := fun i => n.factorization (p i)
  have mem (i) : p i ∈ n.primeFactors := (e i).property
  have prime (i) := (Nat.mem_primeFactors.mp (mem i)).1
  have exp (i) : 0 < a i := by
    apply Nat.pos_of_ne_zero
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact mem i)
  have ge : 3 ≤ p 0 := by
    have := (prime 0).two_le
    have h := (Nat.mem_primeFactors.mp (mem 0)).2.1
    by_contra bad
    rw [show p 0 = 2 by omega] at h
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr h)
  have pq : p 0 < p 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have qr : p 1 < p 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have prod : n = p 0^a 0 * p 1^a 1 * p 2^a 2 := by
    have t := e.toEquiv.prod_comp (fun q => q.val ^ n.factorization q.val)
    rw [Fin.prod_univ_three] at t
    exact (Nat.prod_primeFactors_coe_pow_factorization pos.ne').trans t.symm
  refine ⟨_,_,_,_,_,_,prime 0,prime 1,prime 2,ge,pq,qr,exp 0,exp 1,exp 2,prod,?_⟩
  have cop (i j : Fin 3) (h : p i < p j) : Nat.Coprime (p i^a i) (p j^a j) :=
    (((Nat.coprime_primes (prime i) (prime j)).mpr h.ne).pow_left _).pow_right _
  have eq : sigma 1 n = 2*n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul pos).mp
      ((Nat.perfect_iff_sum_properDivisors pos).mpr perfect.2)
  rw [prod, isMultiplicative_sigma.map_mul_of_coprime
    ((cop 0 2 (lt_trans pq qr)).mul_left (cop 1 2 qr)),
    isMultiplicative_sigma.map_mul_of_coprime (cop 0 1 pq),
    sigma_one_apply_prime_pow (prime 0), sigma_one_apply_prime_pow (prime 1),
    sigma_one_apply_prime_pow (prime 2)] at eq
  exact eq
