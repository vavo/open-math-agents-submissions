import Prior

namespace OMA.S_oeis_a338347
open Finset OMA.R_oeis_a338347_R2
variable {s : ℕ → ℕ} {i q : ℕ}

def oddPart (x : ℕ) := ∏ p ∈ x.primeFactors.erase 2, p

lemma oddPos (x : ℕ) : 0 < oddPart x :=
  Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos

lemma oddSpec {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    p ∣ oddPart x ↔ p ≠ 2 ∧ p ∣ x := by
  have eq : (oddPart x).primeFactors = x.primeFactors.erase 2 :=
    Nat.primeFactors_prod fun t ht => Nat.prime_of_mem_primeFactors (mem_erase.mp ht).2
  have he := Nat.mem_primeFactors_of_ne_zero (p := p) (oddPos x).ne'
  rw [eq,mem_erase,Nat.mem_primeFactors] at he
  simpa [hp,hx.ne'] using he.symm

lemma swap (hs : IsLexEarliest s) (hi : 0 < i) (hq : q.Prime)
    (fresh : ∀ j < i, ¬ q ∣ s j) (u : ℕ) (hu : 0 < u)
    (agree : ∀ p : ℕ, p.Prime → p ∣ s (i-1) → (p ∣ u ↔ p ∣ s i)) :
    s i ≤ q*u := by
  by_contra! bad
  obtain ⟨a,ha,h⟩ := greedy hs i (q*u) hi (Nat.mul_pos hq.pos hu) bad (by
    intro p hp hd
    have no : ¬ p ∣ q := by
      intro d
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp d
      subst p
      exact fresh _ (by omega) hd
    rw [hp.dvd_mul, or_iff_right no, agree p hp hd, step_of_valid hs.1 i hi p hp hd])
  exact fresh a ha (h.symm ▸ dvd_mul_right q u)

lemma boundNew (hs : IsLexEarliest s) (hi : 0 < i) (hq : q.Prime)
    (fresh : ∀ j < i, ¬ q ∣ s j) {v : ℕ} (dv : v ∣ s i)
    (new : ∀ p : ℕ, p.Prime → p ∣ s (i-1) → ¬ p ∣ v) : v ≤ q := by
  have pos := Nat.div_pos (Nat.le_of_dvd (hs.1.1 _) dv) (Nat.pos_of_dvd_of_pos dv (hs.1.1 _))
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_div_cancel' dv]
  apply swap hs hi hq fresh _ pos
  intro p hp d
  refine ⟨fun h => h.trans (Nat.div_dvd_of_dvd dv),fun h => ?_⟩
  rw [← Nat.mul_div_cancel' dv] at h
  exact (hp.dvd_mul.mp h).resolve_left (new p hp d)

lemma predecessor (hs : IsLexEarliest s) (hi : 3 ≤ i) (hq : q.Prime)
    (fresh : ∀ j < i+1, ¬ q ∣ s j) (hit : s (i+1) = 2*q) :
    2 ∣ s i ∧ oddPart (s i) ≤ q ∧ Ready s i (oddPart (s i)) := by
  have same (p : ℕ) (hp : p.Prime) (hd : p ∣ s i) :
      p ∣ s (i+1) ↔ p = 2 := by
    have ne : p ≠ q := fun e => fresh i (by omega) (e ▸ hd)
    rw [hit,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq,or_iff_left ne,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
  have two : 2 ∣ s i := by
    by_contra no
    have le := swap hs (i := i+1) (by omega) hq fresh 1 (by decide) (by
      intro p hp hd
      change p ∣ s i at hd
      exact iff_of_false hp.not_dvd_one (fun h => no ((same p hp hd).mp h ▸ hd)))
    have := hq.pos
    omega
  have prev (p : ℕ) (hp : p.Prime) (d : p ∣ oddPart (s i)) :
      p ∣ s (i-2) ∧ ¬ p ∣ s (i-2-1) := by
    obtain ⟨ne,dv⟩ := (oddSpec hp (hs.1.1 i)).mp d
    obtain ⟨k,hk,hki,h0,h1,h2,start,stop⟩ := hs.1.2.2 p hp i dv
    have nf := (same p hp dv).not.mpr ne
    have e : k = i-2 := by
      by_cases e : i=k
      · exact (nf (e.symm ▸ h1)).elim
      by_cases e' : i=k+1
      · exact (nf (by rw [e']; exact h2)).elim
      omega
    subst k
    exact ⟨h0, start.resolve_left (by omega)⟩
  refine ⟨two,?_,?_⟩
  · apply boundNew hs (i := i-2) (by omega) hq (fun j hj => fresh j (by omega))
    · apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
      apply prod_dvd_prod_of_subset
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
      have dvd : p ∣ oddPart (s i) := dvd_prod_of_mem (fun n => n) hp
      exact Nat.mem_primeFactors.mpr ⟨prime,(prev p prime dvd).1,(hs.1.1 _).ne'⟩
    · exact fun p hp hd d => (prev p hp d).2 hd
  · intro t pos co small
    obtain ⟨k,lt,e⟩ := greedy hs (i+1) (2*t) (by omega) (by omega) (by omega) (by
      intro p hp hd
      change p ∣ s i at hd
      rw [← step_of_valid hs.1 (i+1) (by omega) p hp hd, same p hp hd,
        hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
      exact ⟨fun h => h.elim id (by
        intro dt
        by_contra bad
        exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd dt ((oddSpec hp (hs.1.1 i)).mpr ⟨bad,hd⟩))),Or.inl⟩)
    exact ⟨k,by omega,e⟩

#print axioms predecessor
def mult (n : ℕ) := n/(2*oddPart n)

lemma parameters (hs : IsLexEarliest s) (hi : 3 ≤ i) (hq : q.Prime)
    (fresh : ∀ j < i+1, ¬ q ∣ s j) (hit : s (i+1) = 2*q) :
    0 < mult (s i) ∧ mult (s i) ≤ q ∧
    s i = 2*oddPart (s i)*mult (s i) ∧ smooth (2*oddPart (s i)) (mult (s i)) := by
  have two := (predecessor hs hi hq fresh hit).1
  have pos := hs.1.1 i
  have rad : 2*oddPart (s i) = ∏ p ∈ (s i).primeFactors, p :=
    mul_prod_erase _ (fun n => n) (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,pos.ne'⟩)
  have dvd : 2*oddPart (s i) ∣ s i := rad.symm ▸ Nat.prod_primeFactors_dvd _
  have base := Nat.mul_pos (show 0 < 2 by decide) (oddPos (s i))
  have cover (p : ℕ) (hp : p.Prime) (dv : p ∣ s i) : p ∣ 2*oddPart (s i) := by
    rw [rad]
    exact dvd_prod_of_mem (fun n => n) (Nat.mem_primeFactors.mpr ⟨hp,dv,pos.ne'⟩)
  refine ⟨Nat.div_pos (Nat.le_of_dvd pos dvd) base,?_,(Nat.mul_div_cancel' dvd).symm,
    fun p hp h => cover p hp (h.trans (Nat.div_dvd_of_dvd dvd))⟩
  apply Nat.le_of_mul_le_mul_left _ base
  unfold mult
  rw [Nat.mul_div_cancel' dvd,mul_comm _ q]
  exact swap hs (by omega) hq (fun j hj => fresh j (by omega)) _ base
    (fun p hp _ => ⟨fun d => d.trans dvd,cover p hp⟩)

#print axioms parameters

/-- A finite set of large prime debuts certifies occurrence by index N. -/
theorem certified (hs : IsLexEarliest s) (J : Finset ℕ) {N Q r a j : ℕ}
    (pr : Nat.Prime r)
    (debuts : ∀ i ∈ J, 3 ≤ i ∧ i+4 ≤ N ∧
      ∃ q : ℕ, q.Prime ∧ 2*(2^a*r^j)+1 < q ∧ q ≤ Q ∧
        q ∣ s (i+1) ∧ ∀ k < i+1, ¬ q ∣ s k)
    (many : 2*(2^a*r^j) + (options Q r).card ≤ J.card) :
    ∃ k ≤ N, s k = 2*(2^a*r^j) := by
  have pos := Nat.mul_pos (Nat.pow_pos (show 0 < 2 by decide) (n := a)) (Nat.pow_pos pr.pos (n := j))
  apply window hs J (fun i => oddPart (s i)) (fun i => mult (s i)) pr pos _ _ many
  · intro i hi
    obtain ⟨_,le,q,_,big,_,dv,_⟩ := debuts i hi
    have := Nat.le_of_dvd (hs.1.1 _) dv
    exact ⟨le,by omega⟩
  · intro i hi miss
    obtain ⟨lo,le,q,hq,big,lim,dv,fr⟩ := debuts i hi
    by_cases small : s (i+4) < 2*(2^a*r^j)
    · exact .inl small
    have is2 : s (i+1) = 2*q := by
      by_contra ne
      have absent := miss (i+4) le
      obtain ⟨k,hk,e⟩ := after_debut hs (by omega) hq (by omega) dv fr
        (2*(2^a*r^j)) (by omega) (by omega) (by change _ < s (i+4); omega)
        (.inl (dvd_mul_right _ _)) (.inr (.inl ne))
      exact miss k (by omega) e
    obtain ⟨_,bound,ready⟩ := predecessor hs lo hq fr is2
    obtain ⟨hp,hc,eq,sm⟩ := parameters hs lo hq fr is2
    have co : Nat.Coprime 2 (oddPart (s i)) := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => ((oddSpec Nat.prime_two (hs.1.1 i)).mp d).1 rfl)
    exact .inr ⟨ready,co.pow_left a,oddPos _,bound.trans lim,hp,hc.trans lim,eq,sm⟩

#print axioms certified
end OMA.S_oeis_a338347
