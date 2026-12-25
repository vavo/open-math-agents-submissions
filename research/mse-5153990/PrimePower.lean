import Mathlib.Data.Nat.Fib.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Integer triangle areas at Fibonacci indices 12 p^a

Partial result for https://math.stackexchange.com/questions/5153990
The definition of IsPythagorean follows the statement by @mgv27.
We prove the exclusion for all primes p ≥ 7 and all natural exponents a.
-/

namespace FibArea

lemma binet {K : Type*} [Field K] (u v : K)
    (hu : u^2 = u+1) (hv : v^2 = v+1) (n : ℕ) :
    u^n - v^n = (Nat.fib n : K)*(u-v) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h k =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_add, pow_add, hu, hv]
    rw [pow_succ, pow_succ] at k
    linear_combination h + k

lemma order {K : Type*} [Field K] {q : ℕ} [Fact q.Prime] [CharP K q]
    (x : K) (hx : x^2 = x+1) : x^(q^2 - 1) = 1 := by
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  let f := frobenius K q
  have h : f x ^ 2 = f x + 1 := by simpa using congrArg f hx
  have l : (f x - x)*(f x + x - 1) = 0 := by linear_combination h - hx
  have m : f (f x) = x := by
    rcases mul_eq_zero.mp l with a | a
    · rw [sub_eq_zero.mp a, sub_eq_zero.mp a]
    · have b : f x = 1-x := by linear_combination a
      rw [b,map_sub,map_one,b,sub_sub_cancel]
  apply mul_right_cancel₀ nx
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ q^2 from Nat.one_le_pow _ _ (Fact.out : q.Prime).pos), sq, pow_mul]
  exact m

lemma rankBound {q : ℕ} [Fact q.Prime] (hq : 7 ≤ q) : q ∣ Nat.fib (q^2 - 1) := by
  let K := AlgebraicClosure (ZMod q)
  have c : CharP K q := inferInstance
  have h2 : (2:K) ≠ 0 := by
    simpa using (show ((2:ℕ) : K) ≠ 0 from
      mt (CharP.cast_eq_zero_iff K q 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h5 : (5:K) ≠ 0 := by
    simpa using (show ((5:ℕ) : K) ≠ 0 from
      mt (CharP.cast_eq_zero_iff K q 5).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by decide : 0 < 2)
  let u := (1+d)/2
  let v := (1-d)/2
  have hU : u * 2 = 1+d := div_mul_cancel₀ _ h2
  have hV : v * 2 = 1-d := div_mul_cancel₀ _ h2
  have hu : u^2 = u+1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination (2*u+d-1)*hU + hd
  have hv : v^2 = v+1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination (2*v-d-1)*hV + hd
  have ne : u-v ≠ 0 := by
    have hd' : u-v = d := by
      apply mul_left_cancel₀ h2
      linear_combination hU - hV
    rw [hd'];intro hd0;rw [hd0, zero_pow (by decide)] at hd;exact h5 hd.symm
  have e := binet u v hu hv (q^2-1)
  rw [order u hu,order v hv,sub_self] at e
  exact (CharP.cast_eq_zero_iff K q _).mp ((mul_eq_zero.mp e.symm).resolve_right ne)


theorem descend {p q m a b : ℕ} (hp : p.Prime)
    (h : q ∣ Nat.fib (m*p^a)) (h' : q ∣ Nat.fib b)
    (h0 : ¬ q ∣ Nat.fib m) : p ∣ b := by
  by_contra hn
  have cop := (hp.coprime_iff_not_dvd.mpr hn).pow_left a
  have t := Nat.dvd_gcd h h'
  rw [← Nat.fib_gcd, cop.gcd_mul_right_cancel] at t
  exact h0 (t.trans (Nat.fib_dvd _ _ (Nat.gcd_dvd_left _ _)))

theorem newFactor {p q m a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h7 : 7 ≤ q) (h : q ∣ Nat.fib (m*p^a)) (h0 : ¬ q ∣ Nat.fib m) :
    (q : ZMod p)^2 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hh := descend hp h (rankBound h7) h0
  have e := (ZMod.natCast_eq_zero_iff _ p).mpr hh
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos), Nat.cast_one, Nat.cast_pow, sub_eq_zero] at e
  exact e

theorem unitSquare {p q a : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (h : q ∣ Nat.fib (12*p^a)) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    (q : ZMod p)^2 = 1 := by
  have h0 : ¬ q ∣ Nat.fib 12 := by
    rw [show Nat.fib 12 = 2^4*3^2 by decide]
    intro ht
    rcases hq.dvd_mul.mp ht with u|u
    · exact h2 ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow u) |>.resolve_left hq.ne_one)
    · exact h3 ((Nat.dvd_prime Nat.prime_three).mp (hq.dvd_of_dvd_pow u) |>.resolve_left hq.ne_one)
  apply newFactor hp hq _ h h0
  by_contra! lt
  interval_cases q <;> first | omega | contradiction | norm_num at hq
  have five := descend hp h (show 5 ∣ Nat.fib 5 by decide) h0
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) five

theorem forceNine {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (hy : y^2 = 1) (h : (x-y)^2 = 1) :
    (x+y)^2 = 9 := by
  have q : x * (x-2*y) = 0 := by linear_combination h - hy
  have r := (mul_eq_zero.mp q).resolve_left hx
  linear_combination (x+4*y) * r + 9 * hy

theorem obstruction {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (x y : ZMod p)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ((x+y)^2 = 1 ∧ (x-y)^2 = 1) ∨
      (y^2 = 1 ∧ (x+y)^2 = 81 ∧ (x-y)^2 = 1) ∨
      (y^2 = 1 ∧ (x+y)^2 = 1 ∧ (x-y)^2 = 81)) : False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (show ((2:ℕ) : ZMod p) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using (show ((3:ℕ) : ZMod p) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have bad : (9 : ZMod p) ≠ 81 := by
    intro hh
    apply mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 h3)
    linear_combination -hh
  rcases h with ⟨a,b⟩ | ⟨c,a,b⟩ | ⟨c,a,b⟩
  · apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) hx) hy
    linear_combination a - b
  · exact bad ((forceNine x y hx c b).symm.trans a)
  · rw [← sub_neg_eq_add] at a
    rw [sub_eq_add_neg] at b
    exact bad ((forceNine x (-y) hx (by simpa using c) a).symm.trans b)


variable {p a : ℕ} [Fact p.Prime]

lemma support (hp : 7 ≤ p) {n : ℕ} (h : n ∣ Nat.fib (12*p^a)) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    (n : ZMod p)^2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 1
    · simp [hn]
    obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd hn
    have e := unitSquare (Fact.out : p.Prime) hp hq (hqn.trans h)
      (by rintro rfl;exact h2 hqn) (by rintro rfl;exact h3 hqn)
    obtain ⟨r,rfl⟩ := hqn
    have dr : r ∣ q*r := dvd_mul_left _ _
    have hpos : 0 < r := Nat.pos_of_ne_zero (by intro eq; simp [eq] at h2)
    have er := ih r (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hpos)
      (dr.trans h) (fun d => h2 (d.trans dr)) (fun d => h3 (d.trans dr))
    rw [Nat.cast_mul,mul_pow,e,er,one_mul]

lemma supportInt (hp : 7 ≤ p) {z : ℤ} (h : z ∣ (Nat.fib (12*p^a) : ℤ))
    (h2 : ¬ 2 ∣ z) (h3 : ¬ 3 ∣ z) : (z : ZMod p)^2 = 1 := by
  have d : z.natAbs ∣ Nat.fib (12*p^a) := by simpa using Int.natAbs_dvd_natAbs.mpr h
  have m := support hp d (by
    intro h';apply h2;rw [← Int.dvd_natAbs];exact_mod_cast h') (by
    intro h';apply h3;rw [← Int.dvd_natAbs];exact_mod_cast h')
  have e := congrArg (fun x : ℤ => (x : ZMod p)) (Int.natAbs_sq z)
  simp only [Int.cast_pow, Int.cast_natCast] at e
  exact e.symm.trans m

lemma facts (hp : 7 ≤ p) (a : ℕ) :
    ¬ p ∣ Nat.fib (12*p^a) ∧ (9 : ℤ) ∣ Nat.fib (12*p^a) ∧ ¬ (27 : ℤ) ∣ Nat.fib (12*p^a) := by
  have pp : p.Prime := Fact.out
  refine ⟨?_,?_,?_⟩
  · intro h
    have e := unitSquare pp hp pp h (by omega) (by omega)
    rw [ZMod.natCast_self,zero_pow (by decide)] at e
    exact zero_ne_one e
  · exact_mod_cast (show 9 ∣ Nat.fib 12 by decide).trans (Nat.fib_dvd _ _ (dvd_mul_right 12 (p^a)))
  · intro h
    have t := descend pp (show 27 ∣ Nat.fib (12*p^a) by exact_mod_cast h)
      (show 27 ∣ Nat.fib 36 by decide) (by decide)
    have d : p ∣ 6 := pp.dvd_of_dvd_pow (show p ∣ 6^2 by exact t)
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp d

lemma heavy (hp : 7 ≤ p) {x y t : ℤ} (square : 3 ∣ t → 9 ∣ t)
    (he : (Nat.fib (12*p^a) : ℤ) = t*x*y*(x-y)*(x+y))
    (xo : x % 2 = 0) (yo : y % 2 = 1) (h : 3 ∣ x+y) :
    (y : ZMod p)^2 = 1 ∧ ((x:ZMod p)+y)^2 = 81 ∧ ((x:ZMod p)-y)^2 = 1 := by
  obtain ⟨_,h9,h27⟩ := facts hp a
  rw [he] at h9 h27
  have h3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have ht : ¬ 3 ∣ t := by
    intro d
    apply h27
    rw [show (27:ℤ) = 9*3 by decide]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (square d) _) _) _) h
  have hx : ¬ 3 ∣ x := by
    intro d
    have e : 3 ∣ y := by omega
    apply h27
    rw [show (27:ℤ) = (3*3)*3 by decide]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (mul_dvd_mul
      (dvd_mul_of_dvd_right d _) e) _) h
  have hy : ¬ 3 ∣ y := by omega
  have hw : ¬ 3 ∣ x-y := by omega
  have nr : ¬ 3 ∣ t*x*y*(x-y) := by
    simp only [h3.dvd_mul, or_self, ht, hx, hy, hw, not_false_eq_true]
  have hz : 9 ∣ x+y := by
    obtain ⟨k,hk⟩ := h
    obtain ⟨j,hj⟩ := h9
    rw [hk] at hj
    have e : t*x*y*(x-y)*k = 3*j := by
      apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
      linear_combination hj
    obtain ⟨i,hi⟩ := (h3.dvd_mul.mp (show 3 ∣ t*x*y*(x-y)*k from ⟨j,e⟩)).resolve_left nr
    exact ⟨i, by rw [hk,hi];ring⟩
  refine ⟨supportInt hp (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) (by omega) hy, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := hz
    have d : k ∣ (Nat.fib (12*p^a) : ℤ) := by rw [he,hk]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have s := supportInt hp d (by omega) (by
      rintro ⟨r,hr⟩
      apply h27
      exact ⟨t*x*y*(x-y)*r,by rw [hk,hr];ring⟩)
    have c := congrArg (fun i : ℤ => (i : ZMod p)) hk
    push_cast at c
    rw [c,mul_pow,s];ring
  · have d : x-y ∣ (Nat.fib (12*p^a) : ℤ) := by rw [he];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    simpa using supportInt hp d (by omega) hw

theorem noProduct (hp : 7 ≤ p) {x y t : ℤ} (square : 3 ∣ t → 9 ∣ t)
    (he : (Nat.fib (12*p^a) : ℤ) = t*x*y*(x-y)*(x+y))
    (xo : x % 2 = 0) (yo : y % 2 = 1) : False := by
  have hz : ((Nat.fib (12*p^a) : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (facts hp a).1
  have e := congrArg (fun i : ℤ => (i : ZMod p)) he
  push_cast at e
  have hx : (x : ZMod p) ≠ 0 := by intro h;apply hz;rw [e,h];ring
  have hy : (y : ZMod p) ≠ 0 := by intro h;apply hz;rw [e,h];ring
  apply obstruction hp _ _ hx hy
  by_cases h : 3 ∣ x+y
  · exact Or.inr (Or.inl (heavy hp square he xo yo h))
  by_cases g : 3 ∣ x-y
  · have e' : (Nat.fib (12*p^a) : ℤ) = (-t)*x*(-y)*(x- -y)*(x+ -y) := by rw [he];ring
    obtain ⟨u,v,w⟩ := heavy hp (by simpa using square) e' xo (by omega) (by omega)
    apply Or.inr;apply Or.inr
    simpa [sub_eq_add_neg] using And.intro u (And.intro w v)
  left
  have dz : x+y ∣ (Nat.fib (12*p^a) : ℤ) := by rw [he]; exact dvd_mul_left _ _
  have dw : x-y ∣ (Nat.fib (12*p^a) : ℤ) := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact ⟨by simpa using supportInt hp dz (by omega) h,by simpa using supportInt hp dw (by omega) g⟩

lemma squared (t : ℤ) (h : 3 ∣ t^2) : 9 ∣ t^2 := by
  have d : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  exact pow_dvd_pow_of_dvd (d.dvd_of_dvd_pow h) 2

end FibArea

namespace OMA.S_mse_5153990

/-- `N` is a Pythagorean number: the area of a right triangle with positive integer sides. -/
def IsPythagorean (N : ℕ) : Prop :=
  0 < N ∧ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N

open FibArea

/-- The case of indices 12 times a power of a prime at least seven. -/
theorem primePower (p a : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ¬ IsPythagorean (Nat.fib (12*p^a)) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨_,A,B,C,hA,_,_,htri,harea⟩
  have tri : PythagoreanTriple (A:ℤ) (B:ℤ) (C:ℤ) := by
    unfold PythagoreanTriple
    simp only [sq] at htri
    exact_mod_cast htri
  let k := Int.gcd (A:ℤ) (B:ℤ)
  have pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro e
    have m := (Int.gcd_eq_zero_iff.mp e).1
    omega
  have eq : (Nat.fib (12*p^a) : ℤ) * 2 = (A:ℤ)*B := by
    rw [mul_comm]
    exact_mod_cast harea.symm
  obtain ⟨x,y,hxy,_,parity⟩ := tri.normalize.isPrimitiveClassified_of_coprime
    (Int.gcd_div_gcd_div_gcd pos)
  have r : (Nat.fib (12*p^a) : ℤ) = (k:ℤ)^2*x*y*(x-y)*(x+y) := by
    apply mul_right_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [eq]
    have i : (k:ℤ) * (A / (k:ℤ)) = (A:ℤ) := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have j : (k:ℤ) * (B / (k:ℤ)) = (B:ℤ) := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    rcases hxy with ⟨s,t⟩|⟨s,t⟩ <;> rw [← i, ← j] <;> unfold k <;> rw [s,t] <;> ring
  rcases parity with ⟨h,g⟩|⟨h,g⟩
  · exact noProduct h7 (squared _) r h g
  · have r' : (Nat.fib (12*p^a) : ℤ) = -((k:ℤ)^2)*y*x*(y-x)*(y+x) := by rw [r];ring
    exact noProduct h7 (by simpa using squared (k:ℤ)) r' g h

end OMA.S_mse_5153990

#print axioms OMA.S_mse_5153990.primePower
