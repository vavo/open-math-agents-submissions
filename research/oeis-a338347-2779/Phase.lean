import Route
namespace OMA.S_oeis_a338347
open Finset
variable {s : ℕ → ℕ} {q i : ℕ}

/-- Squarefree product starting at index i. -/
def entry (s : ℕ → ℕ) (i : ℕ) :=
  ∏ p ∈ (s i).primeFactors.filter (fun p => ¬ p ∣ s (i-1)), p

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma entry_pos (s : ℕ → ℕ) (i : ℕ) : 0 < entry s i :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

lemma transfer (hs : IsValid s) (hi : 0 < i) :
    entry s i * rad (s (i+3)) = entry s (i+3) * rad (s (i+2)) := by
  let P := (s (i+2)).primeFactors
  let R := (s (i+3)).primeFactors
  have left : (s i).primeFactors.filter (fun p => ¬ p ∣ s (i-1)) = P \ R := by
    ext p
    simp only [P,R,Nat.mem_primeFactors_of_ne_zero (hs.1 i).ne',mem_sdiff,mem_filter,Nat.mem_primeFactors_of_ne_zero (hs.1 (i+2)).ne',Nat.mem_primeFactors_of_ne_zero (hs.1 (i+3)).ne']
    constructor
    · rintro ⟨⟨hp,d⟩,new⟩
      obtain ⟨_,dv,n⟩ := OMA.R_oeis_a338347_R2.fresh_run hs hp d new
      exact ⟨⟨hp,dv⟩,fun h => n h.2⟩
    · rintro ⟨⟨hp,d⟩,no⟩
      obtain ⟨k,le,ge,h0,h1,h2,before,_⟩ := hs.2.2 _ hp _ d
      have eq : k = i := by
        by_cases e : k = i+2
        · exact (no ⟨hp,by rw [e] at h1; exact h1⟩).elim
        by_cases f : k = i+1
        · exact (no ⟨hp,by rw [f] at h2; exact h2⟩).elim
        omega
      subst k
      exact ⟨⟨hp,h0⟩,before.resolve_left (by omega)⟩
  have right : (s (i+3)).primeFactors.filter (fun p => ¬ p ∣ s (i+3-1)) = R \ P := by
    ext p
    simp only [R,P,mem_sdiff,mem_filter,Nat.mem_primeFactors_of_ne_zero (hs.1 (i+2)).ne',Nat.mem_primeFactors_of_ne_zero (hs.1 (i+3)).ne']
    tauto
  unfold entry rad
  rw [left,right]
  have hP := prod_sdiff (f := fun p => p) (inter_subset_left (s₁ := P) (s₂ := R))
  have hR := prod_sdiff (f := fun p => p) (inter_subset_left (s₁ := R) (s₂ := P))
  rw [sdiff_inter_self_left] at hP hR
  rw [inter_comm] at hR
  change (∏ p ∈ P \ R, p) * (∏ p ∈ R, p) = (∏ p ∈ R \ P, p) * (∏ p ∈ P, p)
  rw [← hP,← hR, mul_left_comm]

#print axioms transfer

lemma slide (hs : IsValid s) (hi : 0 < i) (k D : ℕ)
    (small : ∀ t < k, rad (s (i+3*t+2)) ≤ D * rad (s (i+3*t+3))) :
    entry s i ≤ D^k * entry s (i+3*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (fun t ht => small t (by omega))
    have pos : 0 < rad (s (i+3*k+3)) :=
      prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
    have step : entry s (i+3*k) ≤ D * entry s (i+3*k+3) := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [transfer hs (by omega : 0 < i+3*k),mul_comm D, mul_assoc]
      exact Nat.mul_le_mul_left _ (small k (by omega))
    rw [pow_succ, mul_assoc, show i+3*(k+1) = i+3*k+3 by omega]
    exact h.trans (Nat.mul_le_mul_left _ step)

lemma before_two (hs : IsValid s) {n k : ℕ} (hq : Nat.Prime q)
    (kn : k < n) (near : n ≤ k+2) (fresh : ∀ j < n, ¬ q ∣ s j)
    (hit : s n = 2*q) : entry s k ≤ 2 := by
  have sub : (s k).primeFactors.filter (fun p => ¬ p ∣ s (k-1)) ⊆ ({2} : Finset ℕ) := by
    intro p h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp a
    obtain ⟨d1,d2,_⟩ := OMA.R_oeis_a338347_R2.fresh_run hs hp d b
    have dn : p ∣ s n := by
      rcases (show n=k+1 ∨ n=k+2 by omega) with e|e
      · exact e.symm ▸ d1
      · exact e.symm ▸ d2
    rw [hit,hp.dvd_mul] at dn
    have no : ¬ p ∣ q := fun h => fresh k kn ((Nat.prime_dvd_prime_iff_eq hp hq).mp h ▸ d)
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (dn.resolve_right no))
  have dvd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub
  rw [prod_singleton] at dvd
  exact Nat.le_of_dvd (by decide) dvd

theorem jump (hs : IsValid s) (hi : 0 < i)
    {p n k D : ℕ} (hp : p.Prime) (dp : p ∣ s i) (prev : ¬ p ∣ s (i-1))
    (hq : q.Prime) (fresh : ∀ j < n, ¬ q ∣ s j) (hit : s n = 2*q)
    (gap : n = i+3*k+1 ∨ n = i+3*k+2) (big : 2*D^k < p) :
    ∃ t < k, D * rad (s (i+3*t+3)) < rad (s (i+3*t+2)) := by
  by_contra! small
  have tiny := before_two hs (k := i+3*k) hq (by omega) (by omega) fresh hit
  have dvd : p ∣ entry s i := dvd_prod_of_mem (fun p => p)
    (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dp,(hs.1 i).ne'⟩,prev⟩)
  have low := Nat.le_of_dvd (entry_pos s i) dvd
  have bound := (slide hs hi k D small).trans (Nat.mul_le_mul_left _ tiny)
  rw [mul_comm] at bound
  omega

#print axioms slide
#print axioms before_two
#print axioms jump
end OMA.S_oeis_a338347
