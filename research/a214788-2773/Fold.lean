import Gap
namespace Gap
open QuadraticAlgebra
-- Standard Fibonacci identities as in @jh005479-sudo's A214788.R2,
-- following @thehalvo on A214797.
lemma w_pow {R : Type} [CommRing R] (x : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) ^ x = ⟨(Nat.fib (x + 1) : R) - (Nat.fib x : R), (Nat.fib x : R)⟩ := by
  induction x with
  | zero => ext <;> simp [Nat.fib_one]
  | succ x ih =>
    rw [pow_succ, ih]
    have h : (Nat.fib (x + 1 + 1) : R) = Nat.fib x + Nat.fib (x + 1) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : R)) (Nat.fib_add_two (n := x))
    ext
    · simp [QuadraticAlgebra.omega, h]
    · simp [QuadraticAlgebra.omega]

lemma w_mul_inv {R : Type} [CommRing R] : (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) * (QuadraticAlgebra.omega - 1) = 1 := by
  ext <;> simp [QuadraticAlgebra.omega]
lemma conjugate_power {R : Type} [CommRing R] (j : ℕ) :
    (1-(QuadraticAlgebra.omega : QuadraticAlgebra R 1 1))^j = ⟨(Nat.fib (j+1) : R),-(Nat.fib j : R)⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ,ih]
    ext <;> simp [QuadraticAlgebra.omega,re_mul,im_mul,Nat.fib_add_two]; ring

abbrev K (m : ℕ) := QuadraticAlgebra (ZMod m) 1 1
def W (m : ℕ) : K m := QuadraticAlgebra.omega

lemma periodic {m a b d : ℕ} (per : W m ^ d = 1) (h : a ≡ b [MOD d]) :
    W m ^ a = W m ^ b := by
  have reduce (i : ℕ) : W m ^ i = W m ^ (i%d) := by
    conv_lhs => rw [← Nat.mod_add_div i d,pow_add,pow_mul,per,one_pow,mul_one]
  exact (reduce a).trans ((congrArg (fun i => W m ^ i) (show a%d=b%d from h)).trans (reduce b).symm)

lemma mirror {m A J j : ℕ} (half : W m ^ A = -1) (ev : Even J)
    (hj : j+J ≡ A [MOD 2*A]) :
    W m ^ j = -((1-W m)^J) := by
  have h : W m ^ (2*A)=1 := by rw [mul_comm,pow_mul,half]; ring
  have hi : W m * (1-W m) = -1 := by
    rw [show 1-W m= -(W m-1) by ring,mul_neg,W,w_mul_inv]
  calc
    _ = W m ^ (j+J) * (1-W m)^J := by
      rw [pow_add,mul_assoc,← mul_pow,hi,ev.neg_one_pow,mul_one]
    _ = _ := by rw [periodic h hj,half,neg_one_mul]

lemma fixed {m A J : ℕ} (half : W m ^ A = -1) (ev : Even J)
    (hj : 2*J ≡ A [MOD 2*A]) (hit : m ∣ Nat.fib J + 5) : m ∣ 129 := by
  rw [two_mul J] at hj
  have f := congrArg QuadraticAlgebra.re (mirror half ev hj)
  simp only [W,w_pow,conjugate_power,re_neg] at f
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at h
  have norm : (W m ^ J).norm=1 := by
    rw [map_pow,show (W m).norm = -1 by norm_num [W,norm_def,QuadraticAlgebra.omega],ev.neg_one_pow]
  rw [norm_def,W,w_pow] at norm
  simp only at norm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have a : 2*(Nat.fib (J+1) : ZMod m) = -5 := by linear_combination f + h
  rw [show (Nat.fib J : ZMod m) = -5 by linear_combination h] at norm
  linear_combination (2*(Nat.fib (J+1) : ZMod m)+5)*a - 4*norm

#print axioms fixed
end Gap
