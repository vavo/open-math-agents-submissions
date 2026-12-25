import Fold
namespace Gap

lemma imHit {m j : ℕ} : m ∣ Nat.fib j + 5 ↔ (W m ^ j).im = -5 := by
  rw [← ZMod.natCast_eq_zero_iff, W, w_pow]
  push_cast
  exact eq_neg_iff_add_eq_zero.symm

lemma three {j : ℕ} : 2 ∣ Nat.fib j + 5 ↔ j%3 ≠ 0 := by
  have per : W 2 ^ 3 = 1 := by
    rw [W,w_pow]
    ext <;> decide
  rw [imHit, periodic per (Nat.mod_modEq j 3).symm,W,w_pow]
  have : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases this with h|h|h <;> rw [h] <;> decide

lemma onlyThree {m n A Q J : ℕ} (ev : Even J)
    (cop : m.Coprime n) (odd : Nat.Coprime 2 (m*n))
    (half : W m ^ A = -1) (per : W n ^ Q = 1)
    (hit : 2*(m*n) ∣ Nat.fib J + 5)
    (no : ∀ j, 0<j → j<J → ¬ 2*(m*n) ∣ Nat.fib j+5)
    (j : ℕ) (jp : 0<j) (small : j<J) (pair : Pair A Q J j) : j%3=0 := by
  by_contra ne
  apply no j jp small
  apply odd.mul_dvd_of_dvd_of_dvd (three.mpr ne)
  have h := (dvd_mul_left (m*n) 2).trans hit
  apply cop.mul_dvd_of_dvd_of_dvd
  · have v := imHit.mp ((dvd_mul_right m n).trans h)
    rw [imHit,mirror half ev pair.1,W,conjugate_power,QuadraticAlgebra.im_neg,neg_neg]
    simpa only [W,w_pow] using v
  · rw [imHit,periodic per pair.2]
    exact imHit.mp ((dvd_mul_left n m).trans h)

lemma smallBase {p q D B J : ℕ} (p0 : 29≤p) (pq : p<q) (D0 : 0<D)
    (be : 2*B+D=q*D) (endpt : J+4=2*p*(q*D)) (even : Even (p+1)) (cop : B.Coprime (p+1))
    (res : J%3=1) (lres : ((p+1)*(2*B))%3=1)
    (co : p.Coprime (q*D)) (odd : Nat.Coprime 2 (p*(q*D)))
    (half : W p ^ (p+1) = -1) (per : W (q*D) ^ (2*B) = 1)
    (hit : 2*(p*(q*D)) ∣ Nat.fib J + 5)
    (no : ∀ j, 0<j → j<J → ¬ 2*(p*(q*D)) ∣ Nat.fib j+5) (pp : p.Prime) :
    p=43 := by
  have ev : Even J := by
    rw [even_iff_two_dvd]
    rw [show 2*p*(q*D)=2*(p*(q*D)) by ring] at endpt
    omega
  have h := forced p0 pq D0 be endpt even cop res lres (onlyThree ev co odd half per hit no)
  have dv := fixed half ev h ((dvd_mul_of_dvd_right (dvd_mul_right p (q*D)) 2).trans hit)
  rw [show 129=3*43 by decide] at dv
  rcases pp.dvd_mul.mp dv with v|v
  · have := Nat.le_of_dvd (by decide) v; omega
  exact (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 43)).mp v

#print axioms smallBase
end Gap
