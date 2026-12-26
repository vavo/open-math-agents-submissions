import Base
namespace Entry
open Finset

def separates (p q i : ℕ) := p ∣ v i ∧ ¬ q ∣ v i * v (i+1)

theorem sink_after (S : Finset ℕ) (non : S.Nonempty) (prime : ∀ p ∈ S, Nat.Prime p)
    (K : ℕ) : ∃ p ∈ S, ∀ q ∈ S, q ≠ p → ∃ i ≥ K, separates p q i := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  obtain ⟨p,hp⟩ := non
  by_cases single : ∀ q ∈ S, q = p
  · exact ⟨p,hp,fun q hq ne => (ne (single q hq)).elim⟩
  push Not at single
  obtain ⟨q,hq,ne⟩ := single
  obtain ⟨i,hi,e,he,eq⟩ := pure_late p (prime p hp) K
  have pi : p ∣ v i := by rw [eq];exact dvd_pow_self _ he.ne'
  let active (t : ℕ) := ∃ r ∈ S, r ∣ v t
  have stops : ∃ j ≥ i, ¬ active j := by
    obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (S.sup id+1)
    obtain ⟨j,hj,f,_,hjf⟩ := pure_late r pr i
    refine ⟨j,hj,?_⟩
    rintro ⟨u,hu,du⟩
    rw [hjf] at du
    have er := (Nat.prime_dvd_prime_iff_eq (prime u hu) pr).mp ((prime u hu).dvd_of_dvd_pow du)
    have le : u ≤ S.sup id := Finset.le_sup (f:=id) hu
    omega
  let j := Nat.find stops
  have spec : i ≤ j ∧ ¬ active j := Nat.find_spec stops
  have ji : j ≠ i := by
    intro h
    apply spec.2
    rw [h]
    exact ⟨p,hp,pi⟩
  obtain ⟨k,hk⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  have act (l : ℕ) (il : i ≤ l) (lj : l < j) : active l := by
    by_contra h
    exact Nat.find_min stops lj ⟨il,h⟩
  let T := S.filter fun u => u ∣ v k
  obtain ⟨u,hu,du⟩ := act k (by omega) (by omega)
  have ts : T ⊆ S := filter_subset _ _
  have strict : T ⊂ S := by
    refine ⟨ts,?_⟩
    intro all
    by_cases ik : i = k
    · have d := (mem_filter.mp (all hq)).2
      rw [← ik,eq] at d
      exact ne ((Nat.prime_dvd_prime_iff_eq (prime q hq) (prime p hp)).mp
        ((prime q hq).dvd_of_dvd_pow d))
    obtain ⟨l,hl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
    obtain ⟨w,hw,dw⟩ := act l (by omega) (by omega)
    have d := (mem_filter.mp (all hw)).2
    rw [hl] at d
    exact (prime w hw).not_dvd_one ((adjacent l : Nat.gcd _ _ = 1) ▸ Nat.dvd_gcd dw d)
  obtain ⟨r,hr,good⟩ := ih T strict ⟨u,mem_filter.mpr ⟨hu,du⟩⟩ (fun t ht => prime t (ts ht))
  refine ⟨r,ts hr,?_⟩
  intro t ht diff
  by_cases mem : t ∈ T
  · exact good t mem diff
  refine ⟨k,by omega,(mem_filter.mp hr).2,?_⟩
  intro d
  rcases (prime t ht).dvd_mul.mp d with d|d
  · exact mem (mem_filter.mpr ⟨ht,d⟩)
  · exact spec.2 ⟨t,ht,hk.symm ▸ d⟩
#print axioms sink_after
end Entry
