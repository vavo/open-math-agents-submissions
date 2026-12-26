import Paths
namespace Entry
open Finset OMA.S_oeis_a256224

theorem sparse {M B K : ℕ} (hm : 100 ≤ M) (hb : 1 ≤ B) (size : M^48 < B^(K+1))
    (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime ∧ B ≤ p ∧ p ≤ M)
    (F : Finset (Finset ℕ)) (om : ∀ s ∈ F, s ⊆ P ∧ s.card = 3 ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ m.primeFactors = s ∧ ∀ i ≥ 1, a i ≠ m) :
    F.card ≤ P.card * (K*K) := by
  classical
  have h (p : ℕ) (hp : p ∈ P) := blockers hm (pr p hp).1 (pr p hp).2.2
  choose! w hw using h
  let D (p : ℕ) := P.filter fun q => q ∣ w p
  apply count_paths (D:=D)
  · intro p hp
    have sub : D p ⊆ P := filter_subset _ _
    refine ⟨sub,?_⟩
    have dv : (∏ q ∈ D p, q) ∣ w p := prod_primes_dvd _
      (fun q hq => (pr q (sub hq)).1.prime) (fun q hq => (mem_filter.mp hq).2)
    have low : B^(D p).card ≤ ∏ q ∈ D p, q := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => (pr q (sub hq)).2.1
    by_contra! lt
    exact size.not_ge ((Nat.pow_le_pow_right hb lt).trans
      (low.trans ((Nat.le_of_dvd (hw p hp).1 dv).trans (hw p hp).2.1)))
  · intro s hs
    obtain ⟨sub,card,m,pos,le,fac,miss⟩ := om s hs
    refine ⟨sub,card,?_⟩
    intro p hp
    have pm : p ∣ m := (Nat.mem_primeFactors.mp (fac.symm ▸ hp)).2.1
    obtain ⟨q,prime,ne,qm,qw⟩ := (hw p (sub hp)).2.2 m pos le pm miss
    have hq : q ∈ s := fac ▸ (Nat.mem_primeFactors.mpr ⟨prime,qm,pos.ne'⟩)
    exact ⟨q,hq,ne,mem_filter.mpr ⟨sub hq,qw⟩⟩

#print axioms sparse
end Entry
