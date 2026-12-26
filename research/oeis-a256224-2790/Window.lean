import Gate
namespace Entry

theorem gate_of_primes {p M Q L : ℕ} (hp : p.Prime) (P : Finset ℕ)
    (size : M+1 < P.card) (bounds : ∀ q ∈ P, q.Prime ∧ 3 < q ∧ M < q ∧ q ≤ Q ∧ p*L < q)
    (sieve : ∀ w : ℕ, 0 < w → w ≤ Q*Q*(Q*Q) →
       ∃ T : Finset ℕ, M+1 < T.card ∧ ∀ t ∈ T, 0<t ∧ t ≤ L ∧ t.Coprime w) :
    gate p M Q := by
  classical
  by_contra fail
  obtain ⟨q,hq,k,fq,px,py⟩ := unblocked P size
    (fun q h => ⟨(bounds q h).1,(bounds q h).2.1,(bounds q h).2.2.1,(bounds q h).2.2.2.1⟩) fail
  obtain ⟨pr,big,_,qQ,pL⟩ := bounds q hq
  have cap (i : ℕ) (hi : i < k+3) :=
    (birth_cap pr big fq hi).2.trans (Nat.mul_le_mul qQ qQ)
  obtain ⟨T,sz,ht⟩ := sieve (v (k+1)*v (k+2)) (Nat.mul_pos (positive _) (positive _))
    (Nat.mul_le_mul (cap (k+1) (by omega)) (cap (k+2) (by omega)))
  obtain ⟨r,hr,rx,hit⟩ := first_birth pr fq.1 fq.2
  let F := fun t : ℕ => p*t*r
  have inj : Function.Injective F := fun a b eq =>
    Nat.eq_of_mul_eq_mul_left hp.pos (Nat.eq_of_mul_eq_mul_right hr.pos eq)
  apply fail
  apply many_steps (T.image F) (by rw [Finset.card_image_of_injective T inj]; exact sz)
  intro a ha
  obtain ⟨t,mem,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨pt,tl,tw⟩ := ht t mem
  have ruleF := multiple_rule hr rx (adjacent (k+1))
    ((hp.coprime_iff_not_dvd.mpr px).mul_left (tw.coprime_dvd_right (dvd_mul_right _ _)))
    ((hp.coprime_iff_not_dvd.mpr py).mul_left (tw.coprime_dvd_right (dvd_mul_left _ _)))
  have seen : ∃ i < k+3, v i = F t := by
    by_contra! hh
    have low := (greedy k).2 _ ruleF hh
    rw [hit] at low
    exact pL.not_ge ((Nat.le_of_mul_le_mul_right low hr.pos).trans (Nat.mul_le_mul_left _ tl))
  obtain ⟨i,lt,eq⟩ := seen
  have pi : p ∣ v i := by rw [eq]; exact (dvd_mul_right p t).trans (dvd_mul_right _ _)
  have lo : i ≠ 0 := by intro e; rw [e] at pi; exact hp.not_dvd_one pi
  have ne : i ≠ k+2 := fun e => py (e ▸ pi)
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  exact ⟨j,pi,cap _ lt,cap _ (by omega),eq.symm⟩
#print axioms gate_of_primes
end Entry
