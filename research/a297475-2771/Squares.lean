import Local
namespace Local
open Nat
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

lemma exclude {k a s p q r : ℕ} (h : ¬q ∣ k) (he : k=2^r*(a*s).totient)
    (hp : p.Prime) (hd : q ∣ (a*p).totient) : p.Coprime s := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hs
  apply h
  rw [he]
  exact (hd.trans (totient_dvd_of_dvd (mul_dvd_mul_left a hs))).trans (dvd_mul_left _ _)

lemma strip {k a s p r i : ℕ} (he : k=2^r*((a*p)*s).totient)
    (hc : p.Coprime (a*s)) (hp : p.totient=2^i) :
    k=2^(r+i)*(a*s).totient := by
  rw [mul_comm a,mul_assoc,totient_mul hc,hp,← mul_assoc,← pow_add] at he; exact he

lemma nine' {k s r : ℕ} (h : Narrow k) (h9 : ¬9 ∣ k)
    (hs : 0<s) (ho : Nat.Coprime 2 s) (h5 : Nat.Coprime 5 s) (he : k=2^r*(9*s).totient) : False := by
  have h3 := exclude h9 he (by decide : Nat.Prime 3) (by decide)
  have h7 := exclude h9 he (by decide : Nat.Prime 7) (by decide)
  have h13 := exclude h9 he (by decide : Nat.Prime 13) (by decide)
  have hc : Nat.Coprime 9 s := h3.pow_left 2
  rw [totient_mul hc,show Nat.totient 9=6 by decide,← mul_assoc] at he
  exact nine h hs (((((ho.pow_left 3).mul_left hc).mul_left h5).mul_left h7).mul_left h13) r he

lemma no9 {k s r : ℕ} (h : Narrow k) (h9 : ¬9 ∣ k) (h25 : ¬25 ∣ k)
    (hs : 0<s) (ho : Nat.Coprime 2 s) (he : k=2^r*(9*s).totient) : False := by
  by_cases hf : 5 ∣ s
  · obtain ⟨y,rfl⟩ := hf
    have hy := Nat.pos_of_mul_pos_left hs
    have hy' := (coprime_mul_iff_right.mp ho).2
    by_cases hh : 5 ∣ y
    · obtain ⟨z,rfl⟩ := hh
      have hz := Nat.pos_of_mul_pos_left hy
      have hz' := (coprime_mul_iff_right.mp hy').2
      rw [← mul_assoc 5,← mul_assoc 9] at he
      have h3 := exclude h9 he (by decide : Nat.Prime 3) (by decide)
      have h5 := exclude h25 he (by decide : Nat.Prime 5) (by decide)
      have h7 := exclude h9 he (by decide : Nat.Prime 7) (by decide)
      have h61 := exclude h9 he (by decide : Nat.Prime 61)  (by rw [totient_mul (by decide : Nat.Coprime (9*(5*5)) 61)]; decide)
      have hc : Nat.Coprime (9*(5*5)) z := (h3.pow_left 2).mul_left (h5.pow_left 2)
      rw [totient_mul hc,show Nat.totient (9*(5*5))=120 by decide,← mul_assoc] at he
      exact both h hz ((((hz'.pow_left 3).mul_left hc).mul_left h7).mul_left h61) r he
    have hc := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hh
    rw [← mul_assoc] at he
    exact nine' h h9 hy hy' hc (strip he ((by decide : Nat.Coprime 5 9).mul_right hc)
      (by decide : Nat.totient 5=2^2))
  exact nine' h h9 hs ho ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hf) he

lemma no25' {k s r : ℕ} (h : Narrow k) (h25 : ¬25 ∣ k)
    (hs : 0<s) (ho : Nat.Coprime 2 s) (h3 : Nat.Coprime 3 s) (he : k=2^r*(25*s).totient) : False := by
  have h5 := exclude h25 he (by decide : Nat.Prime 5) (by decide)
  have h11 := exclude h25 he (by decide : Nat.Prime 11) (by decide)
  have h41 := exclude h25 he (by decide : Nat.Prime 41) (by decide)
  have hc : Nat.Coprime 25 s := h5.pow_left 2
  rw [totient_mul hc,show Nat.totient 25=20 by decide,← mul_assoc] at he
  exact twentyfive h hs (((((ho.pow_left 2).mul_left h3).mul_left hc).mul_left h11).mul_left h41) r he

theorem odd_squares {k y r : ℕ} (h : Narrow k) (h9 : ¬9 ∣ k) (h25 : ¬25 ∣ k)
    (hy : 0<y) (ho : Odd y) (he : k=2^r*y.totient) : ¬9 ∣ y ∧ ¬25 ∣ y := by
  have hc := coprime_two_left.mpr ho
  have hn : ¬9 ∣ y := by
    rintro ⟨s,rfl⟩
    exact no9 h h9 h25 (Nat.pos_of_mul_pos_left hy) (coprime_mul_iff_right.mp hc).2 he
  refine ⟨hn,?_⟩
  rintro ⟨s,rfl⟩
  have hs := Nat.pos_of_mul_pos_left hy
  have hs' := (coprime_mul_iff_right.mp hc).2
  by_cases h3 : 3 ∣ s
  · obtain ⟨z,rfl⟩ := h3
    have hz : Nat.Coprime 3 z := by
      apply prime_three.coprime_iff_not_dvd.mpr
      intro hd
      exact hn ((mul_dvd_mul_left 3 hd).trans (dvd_mul_left _ _))
    rw [← mul_assoc] at he
    exact no25' h h25 (Nat.pos_of_mul_pos_left hs) (coprime_mul_iff_right.mp hs').2 hz
      (strip he ((by decide : Nat.Coprime 3 25).mul_right hz) (by decide : Nat.totient 3=2^1))
  exact no25' h h25 hs hs' (prime_three.coprime_iff_not_dvd.mpr h3) he

theorem squares {k x : ℕ} (h : Narrow k) (h9 : ¬9 ∣ k) (h25 : ¬25 ∣ k)
    (hx : 0<x) (he : x.totient=k) : ¬9 ∣ x ∧ ¬25 ∣ x := by
  obtain ⟨a,y,ho,rfl⟩ := exists_eq_two_pow_mul_odd hx.ne'
  have hc := (coprime_two_left.mpr ho).pow_left a
  have hp : (2^a).totient=2^(a-1) := by
    cases a with
    | zero => simp
    | succ j => rw [totient_prime_pow prime_two (by omega)];simp
  rw [totient_mul hc,hp] at he
  have hh := odd_squares h h9 h25 (Nat.pos_of_mul_pos_left hx) ho he.symm
  exact ⟨fun hd => hh.1 (((by decide : Nat.Coprime 9 2).pow_right a).dvd_of_dvd_mul_left hd),
    fun hd => hh.2 (((by decide : Nat.Coprime 25 2).pow_right a).dvd_of_dvd_mul_left hd)⟩

#print axioms squares
end Local
