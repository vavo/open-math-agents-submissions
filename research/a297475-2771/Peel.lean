import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Peel
open Nat

lemma noSquare {x q D p : ℕ} (hp : p.Prime) (hd : p^2 ∣ x)
    (h : x.totient=q*D) (hD : D+1<q) (h₀ : 0<D) (hqp : q ≤ p) : False := by
  have hh := Nat.totient_dvd_of_dvd hd
  rw [h,Nat.totient_prime_pow hp (by decide : 0<2)] at hh
  simp only [show 2-1=1 by decide,pow_one] at hh
  have := Nat.le_of_dvd (Nat.mul_pos (show 0<q by omega) h₀) hh
  have h₁ := Nat.mul_le_mul_right D hqp
  have h₂ := Nat.mul_lt_mul_of_pos_left (show D<p-1 by omega) hp.pos
  omega

lemma large {x q D : ℕ} (hq : q.Prime) (h : x.totient=q*D)
    (hD : D+1<q) (h₀ : 0<D) : ∃ p, p.Prime ∧ p ∣ x ∧ q ∣ p-1 := by
  have hx : x ≠ 0 := (Nat.totient_pos.mp (h.symm ▸ Nat.mul_pos hq.pos h₀ : 0<x.totient)).ne'
  have hd : q ∣ x.totient := h.symm ▸ dvd_mul_right q D
  rw [Nat.totient_eq_prod_factorization hx,Finsupp.prod] at hd
  obtain ⟨p,hp,ht⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  have hm : p ∈ x.primeFactors := hp
  obtain ⟨hpr,hpx,_⟩ := Nat.mem_primeFactors.mp hm
  rcases hq.dvd_mul.mp ht with hpow|hm'
  · have he := (hpr.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hpow)
    have hs : 2 ≤ x.factorization p := by
      by_contra! hh
      rw [show x.factorization p-1=0 by omega,pow_zero] at hpow
      exact hq.not_dvd_one hpow
    exact (noSquare hpr ((pow_dvd_pow p hs).trans (Nat.ordProj_dvd _ _))
      h hD h₀ he.ge).elim
  exact ⟨p,hpr,hpx,hm'⟩

theorem peel {x q D : ℕ} (hq : q.Prime) (h : x.totient=q*D)
    (hD : D+1<q) (h₀ : 0<D) :
    ∃ d y, 0 < d ∧ (q*d+1).Prime ∧ x=(q*d+1)*y ∧ D=d*y.totient := by
  obtain ⟨p,hp,⟨y,he⟩,⟨d,hd⟩⟩ := large hq h hD h₀
  have := hp.one_lt
  have hd' : 0 < d := by by_contra! t;rw [show d=0 by omega,mul_zero] at hd; omega
  have he' : p=q*d+1 := by omega
  have hc : p.Coprime y := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hv
    apply noSquare hp _ h hD h₀ (by have := Nat.le_mul_of_pos_right q hd';omega)
    rw [he,pow_two]
    exact mul_dvd_mul_left _ hv
  refine ⟨d,y,hd',he' ▸ hp,by rw [← he',he],?_⟩
  rw [he,Nat.totient_mul hc,Nat.totient_prime hp,hd,mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left hq.pos h.symm
#print axioms peel
end Peel
