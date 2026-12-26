import Bound

namespace Entry
open OMA.S_oeis_a256224

theorem blockers {M p : ℕ} (hm : 100 ≤ M) (hp : p.Prime) (pm : p ≤ M) :
    ∃ w : ℕ, 0 < w ∧ w ≤ M^48 ∧ ∀ m : ℕ, 0 < m → m ≤ M → p ∣ m →
      (∀ i ≥ 1, a i ≠ m) → ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ m ∧ q ∣ w := by
  obtain ⟨j,d,l,r,gt⟩ := window hm hp pm
  let x := v (j+1)
  let y := v (j+2)
  refine ⟨x*y,Nat.mul_pos (positive _) (positive _),?_,?_⟩
  · have h := Nat.mul_le_mul l r
    convert h using 1
    ring
  intro m pos le div miss
  by_contra! no
  obtain ⟨b,e,hb,eq,fac⟩ := strip (m:=m) (by have := Nat.le_of_dvd pos div; have := hp.two_le;omega)
    (Nat.mem_primeFactors.mpr ⟨hp,div,pos.ne'⟩)
  have epos : e ≠ 0 := by
    intro ez
    rw [ez,pow_zero,mul_one] at eq
    subst b
    have inP := Nat.mem_primeFactors.mpr ⟨hp,div,pos.ne'⟩
    exact (Finset.notMem_erase p _) (fac ▸ inP)
  have free : (x*y).Coprime b := by
    by_contra ng
    obtain ⟨q,pr,qw,qb⟩ := Nat.Prime.not_coprime_iff_dvd.mp ng
    have hq := Nat.mem_primeFactors.mpr ⟨pr,qb,hb.ne'⟩
    rw [fac] at hq
    obtain ⟨ne,qm⟩ := Finset.mem_erase.mp hq
    exact no q pr ne (Nat.mem_primeFactors.mp qm).2.1 qw
  have cop := (free.coprime_dvd_left (dvd_mul_right x y))
  have cy := (free.coprime_dvd_left (dvd_mul_left y x))
  have rule' := eligible hp (m:=b) (k:=j) ⟨d,cop,cy⟩ (a:=m)
    ⟨b,e,1,Nat.pos_of_ne_zero epos,dvd_refl _,by simp,eq⟩
  exact (le.trans_lt gt).not_ge ((greedy j).2 _ rule' fun i _ hi =>
    miss (i+1) (by omega) ((original i).trans hi))

#print axioms blockers
end Entry
