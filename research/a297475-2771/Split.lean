import Rough
namespace Peel
open Nat

def Below (B n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → p ≤ B

lemma coprime_parts {B n y : ℕ} (hn : Above B n) (hy : Below B y) : n.Coprime y :=
  Nat.coprime_of_dvd fun p hp hpn hpy => not_lt.mpr (hy p hp hpy) (hn p hp hpn)

lemma split (B : ℕ) {x : ℕ} (hx : 0<x) :
    ∃ n y, x=n*y ∧ Above B n ∧ Below B y := by
  induction x using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1,1,rfl,fun p hp hd => (hp.not_dvd_one hd).elim,
      fun p hp hd => (hp.not_dvd_one hd).elim⟩
  | prime p hp =>
    rcases le_or_gt p B with h|h
    · refine ⟨1,p,by simp,fun q hq hd => (hq.not_dvd_one hd).elim,?_⟩
      intro q hq hd
      exact (le_of_dvd hp.pos hd).trans h
    · refine ⟨p,1,by simp,?_,fun q hq hd => (hq.not_dvd_one hd).elim⟩
      intro q hq hd
      rwa [← (hp.dvd_iff_eq hq.ne_one).mp hd]
  | mul a b ha hb =>
    obtain ⟨n,y,rfl,hn,hy⟩ := ha (Nat.pos_of_mul_pos_right hx)
    obtain ⟨m,z,rfl,hm,hz⟩ := hb (Nat.pos_of_mul_pos_left hx)
    refine ⟨n*m,y*z,by ring,?_,?_⟩
    · intro p hp hd
      exact (hp.dvd_mul.mp hd).elim (hn p hp) (hm p hp)
    · intro p hp hd
      exact (hp.dvd_mul.mp hd).elim (hy p hp) (hz p hp)

lemma unique_parts {B n m y z : ℕ} (hn : Above B n) (hm : Above B m)
    (hy : Below B y) (hz : Below B z) (he : n*y=m*z) : n=m := by
  apply dvd_antisymm
  · apply (coprime_parts hn hz).dvd_of_dvd_mul_right
    rw [← he];exact dvd_mul_right _ _
  · apply (coprime_parts hm hy).dvd_of_dvd_mul_right
    rw [he];exact dvd_mul_right _ _

lemma small_phi {y B : ℕ} (h : Below B y) (hy : 0<y) : Below B y.totient := by
  intro p hp hd
  rw [Nat.totient_eq_prod_factorization hy.ne',Finsupp.prod] at hd
  obtain ⟨q,hq,ht⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hpr,hqy,_⟩ := Nat.mem_primeFactors.mp (show q ∈ y.primeFactors from hq)
  apply le_trans _ (h q hpr hqy)
  rcases hp.dvd_mul.mp ht with hv|hv
  · exact le_of_dvd hpr.pos (hp.dvd_of_dvd_pow hv)
  · have := hpr.one_lt
    exact (le_of_dvd (show 0<q-1 by omega) hv).trans (by omega)

lemma root_small {D t y : ℕ} (hD : 0<D) (ht : t ∣ D) (he : y.totient=t) :
    Below (D+1) y := by
  intro p hp hd
  have hm := (Nat.totient_dvd_of_dvd hd)
  rw [he,Nat.totient_prime hp] at hm
  have := le_of_dvd hD (hm.trans ht)
  omega

lemma gap {D K n : ℕ} (hD : 0<D) (hk : Above (D+1) K)
    (hn : Above (D+1) n) (hd : n.totient ∣ D*K) : Above (2*D) n := by
  intro p hp hpn
  have hl := hn p hp hpn
  have hm := (Nat.totient_dvd_of_dvd hpn).trans hd
  rw [Nat.totient_prime hp] at hm
  by_contra! h
  have hc : (p-1).Coprime K := by
    apply Nat.coprime_of_dvd
    intro q hq hq' hqk
    have hb := hk q hq hqk
    have he := Nat.totient_even (show 2<p by omega)
    rw [Nat.totient_prime hp,even_iff_two_dvd] at he
    have hh := ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hv => (show q≠2 by omega) ((hq.dvd_iff_eq (by decide : 2≠1)).mp hv))).mul_dvd_of_dvd_of_dvd he hq')
    have := le_of_dvd (show 0<p-1 by omega) hh
    omega
  have := le_of_dvd hD (hc.dvd_of_dvd_mul_right hm)
  omega

theorem forward {D K x : ℕ} (hD : 0<D) (hK : 0<K) (hk : Above (D+1) K)
    (h : x.totient=D*K) :
    ∃ n y, x=n*y ∧ Above (D+1) n ∧ y.totient ∣ D ∧ n.totient*y.totient=D*K := by
  have hx := totient_pos.mp (h.symm ▸ Nat.mul_pos hD hK : 0<x.totient)
  obtain ⟨n,y,rfl,hn,hy⟩ := split (D+1) hx
  rw [Nat.totient_mul (coprime_parts hn hy)] at h
  have hc := coprime_parts hk (small_phi hy (Nat.pos_of_mul_pos_left hx))
  refine ⟨n,y,rfl,hn,hc.symm.dvd_of_dvd_mul_right ?_,h⟩
  rw [← h];exact dvd_mul_left _ _

theorem backward {D K n t y : ℕ} (hD : 0<D) (hn : Above (D+1) n)
    (ht : t ∣ D) (he : n.totient*t=D*K) (hy : y.totient=t) :
    (n*y).totient=D*K := by
  rw [Nat.totient_mul (coprime_parts hn (root_small hD ht hy)),hy,he]

theorem branch_bound {D K n t u : ℕ} (hD : 0<D) (hK : 0<K) (hk : Above (D+1) K)
    (hn : Above (D+1) n) (ht : t ∣ D) (he : n.totient*t=D*K)
    (hu : 12*u+7 ≤ 21*t) : 12*(n*u)+7 ≤ 21*(D*K) := by
  have hc : t.Coprime K := Nat.coprime_of_dvd fun p hp hd hpk =>
    (show ¬D+1<p by have := le_of_dvd hD (hd.trans ht); omega) (hk p hp hpk)
  have ho : Odd K := coprime_two_left.mp (prime_two.coprime_iff_not_dvd.mpr
    fun hd => by have := hk 2 prime_two hd; omega)
  have hx : 0<n.totient*t := he.symm ▸ Nat.mul_pos hD hK
  have hpos := totient_pos.mp (Nat.pos_of_mul_pos_right hx)
  have hg := gap hD hk hn (by rw [← he];exact dvd_mul_right _ _)
  have h := carry_rough hD ho hc hpos hg (dvd_of_eq he) hu
  rwa [he] at h

#print axioms forward
#print axioms backward
#print axioms unique_parts
#print axioms branch_bound
end Peel
