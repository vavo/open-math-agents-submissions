import Return
namespace Peel
open Nat

def Above (B n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → B < p

lemma Above.of_dvd {B a b : ℕ} (h : Above B b) (hd : a ∣ b) : Above B a :=
  fun p hp hpa => h p hp (hpa.trans hd)

lemma even_cost {D K t n : ℕ} (hd : n.totient*t ∣ D*K)
    (hn : 2<n) : 2*t ∣ D*K :=
  (mul_dvd_mul_right (even_iff_two_dvd.mp (totient_even hn)) t).trans hd

lemma above_two {D a : ℕ} (hD : 0<D) (ha : 1<a) (h : Above (2*D) a) : 2<a := by
  by_contra! hl
  have := h 2 Nat.prime_two (by rw [show a=2 by omega])
  omega

theorem distortion {D K n t : ℕ} (hD : 0<D) (hk : Odd K) (ht : t.Coprime K)
    (hn : 0<n) (hb : Above (2*D) n) (hd : n.totient*t ∣ D*K) :
    3*t*n < 3*t*n.totient+n := by
  induction n using Nat.recOnPrimeCoprime generalizing t with
  | zero => omega
  | prime_pow p j hp =>
    cases j with
    | zero => simp
    | succ j =>
      have h := hb p hp (dvd_pow_self _ (Nat.succ_ne_zero _))
      have hl : 2 < p^(j+1) := lt_of_lt_of_le (by omega : 2<p)
        (le_of_dvd hn (dvd_pow_self _ (Nat.succ_ne_zero _)))
      have htt := le_of_dvd hD (((coprime_two_left.mpr hk).mul_left ht).dvd_of_dvd_mul_right
        (even_cost hd hl))
      rw [Nat.totient_prime_pow hp (by omega),Nat.add_sub_cancel,pow_succ]
      have hu := mul_lt_mul_of_pos_left (show 3*t<p by omega) (pow_pos hp.pos j)
      have he : p-1+1=p := Nat.sub_add_cancel hp.pos
      nlinarith only [hu,congrArg (fun x => 3*t*p^j*x) he]
  | coprime a b ha hb' hc ia ib =>
    have h₁ := hb.of_dvd (dvd_mul_right a b)
    have h₂ := hb.of_dvd (dvd_mul_left b a)
    rw [Nat.totient_mul hc] at hd ⊢
    have ht' := (coprime_two_left.mpr hk).mul_left ht
    have da : a.totient*(2*t) ∣ D*K := by
      rw [← mul_assoc]
      exact (mul_dvd_mul_right (mul_dvd_mul_left _
        (even_iff_two_dvd.mp (totient_even (above_two hD hb' h₂)))) t).trans hd
    have db : b.totient*(2*t) ∣ D*K := by
      rw [← mul_assoc, mul_comm _ 2]
      exact (mul_dvd_mul_right (mul_dvd_mul_right
        (even_iff_two_dvd.mp (totient_even (above_two hD ha h₁))) b.totient) t).trans hd
    have la := Nat.mul_lt_mul_of_pos_right (ia ht' (by omega) h₁ da) (show 0<b by omega)
    have lb := Nat.mul_lt_mul_of_pos_left (ib ht' (by omega) h₂ db) (totient_pos.mpr (show 0<a by omega))
    have lc := Nat.mul_le_mul_right b (totient_le a)
    nlinarith only [la,lb,lc]

theorem carry_rough {D K n t u : ℕ} (hD : 0<D) (hk : Odd K) (ht : t.Coprime K)
    (hn : 0<n) (hb : Above (2*D) n) (hd : n.totient*t ∣ D*K)
    (hu : 12*u+7 ≤ 21*t) : 12*(n*u)+7 ≤ 21*(n.totient*t) := by
  have h := distortion hD hk ht hn hb hd
  have h' := Nat.mul_le_mul_left n hu
  nlinarith
#print axioms carry_rough
end Peel
