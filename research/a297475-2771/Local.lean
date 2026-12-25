import Return
namespace Local
open Nat
def Narrow (k : ℕ) := ∀ a b : ℕ, a.totient=k → b.totient=k → b ≤ 2*a

lemma db {m : ℕ} (hm : 2 ∣ m) (r : ℕ) : (2^r*m).totient=2^r*m.totient := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_assoc,Nat.totient_mul_of_prime_of_dvd prime_two
      (hm.trans (dvd_mul_left _ _)),ih,mul_assoc]

lemma bad {k s a b f C : ℕ} (h : Narrow k) (hs : 0<s) (hc : C.Coprime s)
    (ha : a.totient=f) (hb : b.totient=f) (hd : 2*a<b) (h₁ : a ∣ C)
    (h₂ : b ∣ C) (he : k=f*s.totient) : False := by
  have ht := h (a*s) (b*s) (by rw [totient_mul (hc.of_dvd_left h₁),ha,he])
    (by rw [totient_mul (hc.of_dvd_left h₂),hb,he])
  rw [← mul_assoc] at ht
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hd hs)) ht

lemma extend {k s a b f C : ℕ} (h : Narrow k) (hs : 0<s) (hc : C.Coprime s)
    (h2 : 2 ∣ C) (ha : a.totient=f) (hb : b.totient=f) (hd : 2*a<b)
    (h₁ : a ∣ C) (h₂ : b ∣ C) (h₃ : 2 ∣ a) (h₄ : 2 ∣ b)
    (r : ℕ) (he : k=2^r*f*s.totient) : False := by
  have h' := ((hc.of_dvd_left h2).pow_left r).mul_left hc
  refine bad (a:=2^r*a) (b:=2^r*b) h hs h' ?_ ?_ ?_
    (mul_dvd_mul_left _ h₁) (mul_dvd_mul_left _ h₂) he
  · rw [db h₃,ha]
  · rw [db h₄,hb]
  · rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hd (by positivity)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
lemma nine {k s : ℕ} (h : Narrow k) (hs : 0<s)
    (hc : (8*9*5*7*13).Coprime s) (r : ℕ) (he : k=2^r*6*s.totient) : False := by
  match r with
  | 0 => exact bad (a:=7) (b:=18) (f:=6) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) he
  | 1 => exact bad (a:=13) (b:=42) (f:=12) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) he
  | 2 => exact bad (a:=39) (b:=90) (f:=24) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) he
  | r+3 => exact extend (a:=104) (b:=210) (f:=48) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r
                 (by rw [he,pow_add,mul_assoc (2^r)];rfl)

lemma both {k s : ℕ} (h : Narrow k) (hs : 0<s)
    (hc : (8*9*25*7*61).Coprime s) (r : ℕ) (he : k=2^r*120*s.totient) : False := by
  match r with
  | 0 => exact bad (a:=175) (b:=450) (f:=120) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) he
  | r+1 => exact extend (a:=488) (b:=1050) (f:=240) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r
                 (by rw [he,pow_succ,mul_assoc (2^r)];rfl)

lemma twentyfive {k s : ℕ} (h : Narrow k) (hs : 0<s)
    (hc : (4*3*25*11*41).Coprime s) (r : ℕ) (he : k=2^r*20*s.totient) : False := by
  match r with
  | 0 => exact bad (a:=25) (b:=66) (f:=20) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) he
  | 1 => exact bad (a:=55) (b:=150) (f:=40) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) he
  | r+2 => exact extend (a:=164) (b:=330) (f:=80) h hs hc (by decide) (by decide)
                 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r
                 (by rw [he,pow_add,mul_assoc (2^r)];rfl)

#print axioms nine
#print axioms both
#print axioms twentyfive
end Local
