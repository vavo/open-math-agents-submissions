import Eval
import Mathlib.Tactic.NormNum.NatFib
namespace Gap

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma factors {q : ℕ} (qp : q.Prime) (r : q%12=11) (d : q ∣ Nat.fib 82 + 5) :
    q=179 ∨ q=892559 := by
  rw [show Nat.fib 82 + 5=2*2*3*103*179*283*1097*892559 by norm_num] at d
  simp only [qp.dvd_mul,Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 103),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 179),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 283),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 1097),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 892559)] at d
  omega

lemma exceptional {q f J : ℕ} (qp : q.Prime) (r : q%12=11) (per : W q ^ (q-1) = 1)
    (e : J+4=86*(q*q^f)) (f0 : 0<f) (hit : q*q^f ∣ Nat.fib J + 5) : False := by
  have q1 : q ≡ 1 [MOD q-1] := by
    have z : q-1 ≡ 0 [MOD q-1] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    simpa [Nat.sub_add_cancel qp.one_lt.le] using z.add_right 1
  have d : J ≡ 82 [MOD q-1] := by
    apply Nat.ModEq.add_right_cancel' 4
    rw [e]
    simpa using (q1.mul (q1.pow f)).mul_left 86
  have hd := imHit.mp ((dvd_mul_right q _).trans hit)
  rw [periodic per d] at hd
  have ⟨sq,ne⟩ := bad (factors qp r (imHit.mpr hd))
  have sd : J ≡ 86*q-4 [MOD q*(q-1)] := by
    apply Nat.ModEq.add_right_cancel' 4
    rw [e,Nat.sub_add_cancel (show 4≤86*q by omega)]
    simpa using ((q1.pow f).mul_left' q).mul_left 86
  have hh := imHit.mp ((Nat.mul_dvd_mul_left q (dvd_pow_self q f0.ne')).trans hit)
  rw [periodic sq sd] at hh
  exact ne (imHit.mpr hh)

theorem earlier {p q f B J : ℕ} (p0 : 29≤p) (pq : p<q) (f0 : 0<f)
    (be : 2*B+q^f=q*q^f) (endpt : J+4=2*p*(q*q^f)) (even : Even (p+1)) (cop : B.Coprime (p+1))
    (res : J%3=1) (lres : ((p+1)*(2*B))%3=1)
    (co : p.Coprime (q*q^f)) (odd : Nat.Coprime 2 (p*(q*q^f)))
    (half : W p ^ (p+1) = -1) (per : W (q*q^f) ^ (2*B) = 1)
    (hit : 2*(p*(q*q^f)) ∣ Nat.fib J + 5) (pp : p.Prime)
    (qp : q.Prime) (r : q%12=11) (split : W q ^ (q-1) = 1) :
    ∃ j, 0<j ∧ j<J ∧ 2*(p*(q*q^f)) ∣ Nat.fib j+5 := by
  by_contra! no
  have k := smallBase p0 pq (pow_pos qp.pos f) be endpt even cop res lres co odd half per hit no pp
  subst p
  exact exceptional qp r split endpt f0 ((dvd_mul_of_dvd_right (dvd_mul_left _ 43) 2).trans hit)

#print axioms earlier
end Gap
