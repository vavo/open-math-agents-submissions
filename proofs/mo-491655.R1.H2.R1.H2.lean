import OMAReductions.R_mo_491655_R1_H2_R1
import Mathlib

-- Period congruence from the merged proofs/mo-491655.R1.H2.lean.



-- LaurentBridge
section

/-!
# Laurent constant terms as polynomial coefficients

`CT_xy(ω^k · Φ P) = [x^k][y^k] P` for `ω = x⁻¹y⁻¹` and `Φ : R[y][x] → R[x^±][y^±]`.
-/

open LaurentPolynomial

namespace MO491655

variable {R : Type*} [CommRing R]

lemma toLaurent_coeff_nat (q : Polynomial R) (n : ℕ) : (Polynomial.toLaurent q).coeff (n:ℤ) = q.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ n

lemma coeff_T_mul (k : ℤ) (f : LaurentPolynomial R) (n : ℤ) : (T k * f).coeff n = f.coeff (n - k) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]; congr 1; ring

lemma coeff_C_mul' (c : R) (f : LaurentPolynomial R) (n : ℤ) : (C c * f).coeff n = c * f.coeff n := by
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]; simp

/-- Two-variable Laurent embedding: outer polynomial variable ↦ outer `T`, inner ↦ inner `T`. -/
noncomputable def Φ : Polynomial (Polynomial R) →+* LaurentPolynomial (LaurentPolynomial R) :=
  Polynomial.toLaurent.comp (Polynomial.mapRingHom Polynomial.toLaurent)

lemma Φ_X : Φ (Polynomial.X : Polynomial (Polynomial R)) = T 1 := by
  simp [Φ]

lemma Φ_CX : Φ (Polynomial.C Polynomial.X : Polynomial (Polynomial R)) = C (T 1) := by
  simp [Φ]

lemma ct2 (P : Polynomial (Polynomial R)) (k : ℕ) :
    ((T (-(k:ℤ)) * (C (T (-(k:ℤ))) * Φ P)).coeff 0).coeff 0 = (P.coeff k).coeff k := by
  rw [coeff_T_mul, coeff_C_mul', zero_sub, neg_neg, Φ, RingHom.comp_apply, toLaurent_coeff_nat,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map, coeff_T_mul, zero_sub, neg_neg, toLaurent_coeff_nat]

end MO491655

end

-- RegBridge
section

/-!
# Registered H2 quantities as polynomial coefficients over ℤ

With `ω = x⁻¹y⁻¹`: `A = ω·Φ v₁`, `BE = ω²·Φ(uℓ)`, hence `CT D^m = [x^{2m}y^{2m}] Dp^m` and
`CT A D^{m-1} = [x^{2m-1}y^{2m-1}] v₁ Dp^{m-1}`.
-/

open LaurentPolynomial

namespace MO491655

/-- Cleared-denominator pieces over `ℤ[y][x]` (outer variable x). -/
noncomputable def PX : Polynomial (Polynomial ℤ) := Polynomial.X
noncomputable def PY : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
noncomputable def ax : Polynomial (Polynomial ℤ) := (1+PX)*(PX+2)
noncomputable def bx : Polynomial (Polynomial ℤ) := 2*(1+PX)
noncomputable def ay : Polynomial (Polynomial ℤ) := (1+PY)*(PY+2)
noncomputable def byy : Polynomial (Polynomial ℤ) := 2*(1+PY)
noncomputable def v1 : Polynomial (Polynomial ℤ) := ax*ay + bx*byy - PX*PY
noncomputable def Dp : Polynomial (Polynomial ℤ) := v1^2 - 4*(bx*ay)*(ax*byy)

lemma ω_pow (n : ℕ) : ((T (-1) * C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)))^n
    = T (-(n:ℤ)) * C (T (-(n:ℤ))) := by
  rw [mul_pow, T_pow, ← map_pow, T_pow]; congr 2 <;> ring_nf

theorem reg_W (m : ℕ) (hm : 1 ≤ m) :
    let xu : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*(1+2*T (-1))
    let xv : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*2*T (-1)
    let yu : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*(1+2*T (-1)))
    let yv : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*2*T (-1))
    let A := xu*yu+xv*yv-1
    let B := xv*yu
    let E := xu*yv
    let D := A^2-4*B*E
    (-3*(((D^m).coeff 0).coeff 0)-8*(((A*D^(m-1)).coeff 0).coeff 0)
      = -3*((Dp^m).coeff (2*m)).coeff (2*m) - 8*(((v1*Dp^(m-1)).coeff (2*m-1)).coeff (2*m-1))) := by
  intro xu xv yu yv A B E D
  set u : LaurentPolynomial (LaurentPolynomial ℤ) := T 1
  set ui : LaurentPolynomial (LaurentPolynomial ℤ) := T (-1)
  set cu : LaurentPolynomial (LaurentPolynomial ℤ) := C (T 1)
  set cui : LaurentPolynomial (LaurentPolynomial ℤ) := C (T (-1))
  have hu : u * ui = 1 := by simp only [u, ui, ← T_add]; norm_num
  have hcu : cu * cui = 1 := by simp only [cu, cui, ← map_mul, ← T_add]; norm_num
  have Φ2 : Φ (2 : Polynomial (Polynomial ℤ)) = 2 := map_ofNat Φ 2
  have Φx : Φ ax = (1+u)*(u+2) := by simp [ax, PX, Φ_X, u, Φ2]
  have Φbx : Φ bx = 2*(1+u) := by simp [bx, PX, Φ_X, u, Φ2]
  have Φy : Φ ay = (1+cu)*(cu+2) := by simp [ay, PY, Φ_CX, cu, Φ2]
  have Φby : Φ byy = 2*(1+cu) := by simp [byy, PY, Φ_CX, cu, Φ2]
  have Φv : Φ v1 = Φ ax * Φ ay + Φ bx * Φ byy - u*cu := by
    simp [v1, Φ_X, Φ_CX, PX, PY, u, cu]
  have h1 : xu = ui * Φ ax := by rw [Φx]; linear_combination (-(1+u))*hu
  have h2 : xv = ui * Φ bx := by rw [Φbx]; ring
  have h3 : yu = cui * Φ ay := by
    rw [Φy]; simp only [yu, map_mul, map_add, map_one, map_ofNat]; linear_combination (-(1+cu))*hcu
  have h4 : yv = cui * Φ byy := by
    rw [Φby]; simp only [yv, map_mul, map_add, map_one, map_ofNat]; ring
  have eA : A = (ui*cui) * Φ v1 := by
    simp only [A]; rw [h1, h2, h3, h4, Φv]; linear_combination (cu*cui)*hu + hcu
  have eD : D = (ui*cui)^2 * Φ Dp := by
    simp only [D, B, E]; rw [eA, h1, h2, h3, h4]; simp only [Dp, map_sub, map_mul, map_pow, map_ofNat]; ring
  have hω : ∀ n : ℕ, (ui*cui)^n = T (-(n:ℤ)) * C (T (-(n:ℤ))) := fun n => ω_pow n
  have eDm : D^m = T (-((2*m:ℕ):ℤ)) * (C (T (-((2*m:ℕ):ℤ))) * Φ (Dp^m)) := by
    rw [eD, mul_pow, ← pow_mul, hω, map_pow, mul_assoc]
  have eAD : A * D^(m-1) = T (-((2*m-1:ℕ):ℤ)) * (C (T (-((2*m-1:ℕ):ℤ))) * Φ (v1 * Dp^(m-1))) := by
    rw [← mul_assoc, ← hω, eA, eD, map_mul, map_pow, show 2*m-1 = 1 + 2*(m-1) by omega, pow_add,
      pow_mul]; ring
  rw [eDm, eAD, ct2, ct2]

end MO491655

end

-- Quadratic
section

/-!
# MO-491655 unified core, layer 0: central quadratic identity

Shared by H1 and H2: the registered `seq` coefficient, the bridge CT_z(α+βz+γ/z)^(p-1),
the threshold half-power identity and the pencil lemma all reduce to the two lemmas here.
-/

open Polynomial Finset

namespace MO491655

variable {R : Type*} [CommRing R]

lemma sum_range_even (n : ℕ) (g : ℕ → R) (hg : ∀ l ≤ n, ¬ Even l → g l = 0) :
    ∑ l ∈ range (n+1), g l = ∑ j ∈ range (n/2+1), g (2*j) := by
  symm
  rw [← Finset.sum_image (s := range (n/2+1)) (g := fun j => 2*j) (f := g)
    (by intro x _ y _ h; simpa using h)]
  apply Finset.sum_subset
  · intro l hl; simp only [mem_image, mem_range] at hl ⊢; obtain ⟨j, hj, rfl⟩ := hl; omega
  · intro l hl hl'; simp only [mem_range] at hl; apply hg l (by omega); rintro ⟨j, rfl⟩; apply hl'
    simp only [mem_image, mem_range]; exact ⟨j, by omega, by ring⟩

lemma coeff_even_part (a c : R) (l : ℕ) :
    ((C a * X^2 + C c)^l).coeff l = if Even l then (l.choose (l/2) : R) * (a*c)^(l/2) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have : ∀ i ∈ range (l+1), ((C a * X^2)^i * (C c)^(l-i) * (l.choose i : R[X])).coeff l
      = if l = 2*i then (l.choose i : R) * a^i * c^(l-i) else 0 := by
    intro i _
    rw [show (C a * X^2)^i * (C c)^(l-i) * (l.choose i : R[X])
        = C ((l.choose i : R) * a^i * c^(l-i)) * X^(2*i) by simp only [map_mul, map_pow, map_natCast]; ring,
      coeff_C_mul_X_pow]
  rw [sum_congr rfl this]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [sum_eq_single j]
    · simp only [if_pos (show j + j = 2*j by ring), show (j+j)/2 = j by omega,
        show j + j - j = j by omega, mul_pow]; ring
    · intro i _ hi; rw [if_neg]; omega
    · intro hj; simp only [mem_range] at hj; omega
  · apply sum_eq_zero; intro i _; rw [if_neg]; rintro rfl; exact h ⟨i, by ring⟩

/-- Coefficient of `X^n` in `(aX²+bX+c)^n`: the registered `seq` shape. -/
theorem coeff_trinomial (a b c : R) (n : ℕ) :
    ((C a * X^2 + C b * X + C c)^n).coeff n =
      ∑ j ∈ range (n/2+1), (n.choose (2*j) * Nat.centralBinom j : R) * (a*c)^j * b^(n-2*j) := by
  rw [show C a * X^2 + C b * X + C c = C b * X + (C a * X^2 + C c) by ring, add_pow,
    finsetSum_coeff]
  have : ∀ k ∈ range (n+1), ((C b * X)^k * (C a * X^2 + C c)^(n-k) * (n.choose k : R[X])).coeff n
      = (n.choose k : R) * b^k * ((C a * X^2 + C c)^(n-k)).coeff (n-k) := by
    intro k hk
    rw [show (C b * X)^k * (C a * X^2 + C c)^(n-k) * (n.choose k : R[X])
        = X^k * (C ((n.choose k : R) * b^k) * (C a * X^2 + C c)^(n-k)) by
          simp only [map_mul, map_pow, map_natCast]; ring,
      coeff_X_pow_mul', if_pos (by simp at hk; omega), coeff_C_mul]
  rw [sum_congr rfl this, ← sum_range_reflect]
  simp only [coeff_even_part]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_even n]
  · apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
    have h1 : n - (n - 2*j) = 2*j := by omega
    rw [h1, if_pos ⟨j, by ring⟩, show 2*j/2 = j by omega, Nat.choose_symm (by omega : 2*j ≤ n),
      Nat.centralBinom_eq_two_mul_choose]; ring
  · intro l hln hl
    rw [show n - (n - l) = l by omega, if_neg hl, mul_zero]

/-! ## Characteristic p -/

section CharP
variable {p : ℕ} [Fact p.Prime]

-- The next four lemmas are the public helpers of the kernel-checked reduction `mo-491655.R1_1.lean`.
theorem cast_ne {k : ℕ} (hk : k<p) (h0 : k≠0) : (k:ZMod p)≠0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun hd => (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).not_gt hk

theorem choose_top (k : ℕ) (hk : k < p) : ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : k < p := by omega
    have hz := cast_ne hk (Nat.succ_ne_zero k)
    have h := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show k≤p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega),ZMod.natCast_self,
      zero_sub,ih h1] at h
    apply mul_right_cancel₀ hz
    simp only [Nat.cast_succ]
    calc
      _ = (-1:ZMod p)^k * (-1-(k:ZMod p)) := h
      _ = _ := by simp only [pow_succ]; ring

theorem half_mod (m : ℕ) (hm : 2*m+1=p) : 2*(m:ZMod p) = -1 := by
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hm
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination h

theorem central_half (m : ℕ) (hm : 2*m+1=p) (k : ℕ) (hk : k ≤ m) :
    (Nat.centralBinom k : ZMod p) = (-4)^k*(m.choose k:ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := cast_ne (p:=p) (k:=k+1) (by omega) (by omega)
    have hc := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hb := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq m k)
    have hh := half_mod m hm
    push_cast [Nat.cast_sub (by omega : k ≤ m)] at hc hb
    rw [ih (by omega)] at hc
    apply mul_left_cancel₀ hz
    simp only [Nat.cast_succ,pow_succ]
    calc
      _ = 2*(2*(k:ZMod p)+1)*((-4)^k*(m.choose k:ZMod p)) := hc
      _ = _ := by
        linear_combination 2*((-4:ZMod p)^k)*(m.choose k:ZMod p)*hh + 4*((-4:ZMod p)^k)*hb

/-- Transport a natural-number congruence mod p into any characteristic-p ring. -/
lemma cast_of_zmod [CharP R p] {u v : ℕ} {w : ℤ} (h : (u : ZMod p) = w * (v : ZMod p)) :
    (u : R) = w * (v : R) := by
  have := congrArg (ZMod.castHom (dvd_refl p) R) h
  simpa using this

/-- **Central quadratic identity** (P02.1): `[u^(p-1)](au²+bu+c)^(p-1) = (b²-4ac)^((p-1)/2)`
in every commutative ring of characteristic `p`. -/
theorem central_quadratic [CharP R p] (m : ℕ) (hm : 2*m+1 = p) (a b c : R) :
    ((C a * X^2 + C b * X + C c)^(2*m)).coeff (2*m) = (b^2 - 4*a*c)^m := by
  rw [coeff_trinomial, show 2*m/2 = m by omega,
    show b^2 - 4*a*c = (-4*(a*c)) + b^2 by ring, add_pow]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  have key : (((2*m).choose (2*j) * Nat.centralBinom j : ℕ) : ZMod p)
      = ((-4)^j : ℤ) * (m.choose j : ZMod p) := by
    push_cast
    rw [show 2*m = p-1 by omega, choose_top (2*j) (by omega), central_half m hm j (by omega)]
    simp [pow_mul]
  have := cast_of_zmod (R := R) key
  push_cast at this
  rw [this, show 2*m - 2*j = 2*(m-j) by omega, pow_mul]; ring

end CharP

/-! ## The quadratic pencil (P02.Pencil) -/

/-- `C_m(A,B) = [u^m](u²+Au+B)^m`. -/
def Cm (m : ℕ) (A B : R) : R :=
  ∑ j ∈ range (m/2+1), (m.choose (2*j) * Nat.centralBinom j : R) * A^(m-2*j) * B^j

lemma Cm_eq_coeff (m : ℕ) (A B : R) :
    Cm m A B = ((C 1 * X^2 + C A * X + C B)^m).coeff m := by
  rw [coeff_trinomial, Cm]; apply sum_congr rfl; intros; ring

lemma Cm_neg (m : ℕ) (A B : R) : Cm m (-A) B = (-1)^m * Cm m A B := by
  rw [Cm, Cm, mul_sum]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [neg_pow A, show (-1:R)^m = (-1)^(m-2*j) * ((-1)^2)^j by
    rw [← pow_mul, ← pow_add, show m - 2*j + 2*j = m by omega]]
  simp; ring

open Polynomial.Bivariate in
lemma coeff_swap (P : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [(monomial n).map_add, map_add, coeff_add, hf, hg]
    | monomial k r =>
      rw [Bivariate.swap_monomial_monomial]; simp only [coeff_monomial]
      by_cases h1 : k = i <;> by_cases h2 : n = j <;> simp [h1, h2, coeff_monomial]

open Polynomial.Bivariate in
/-- **Pencil lemma** (P02.Pencil). For quadratics f, g over a ring of characteristic p = 2m+1,
`[u^(p-1)](fg)^m = C_m(4L, Δf·Δg)` with `4L = 4ah+4cd-2be`. No splitting or GL₂ covariance. -/
theorem pencil {p : ℕ} [Fact p.Prime] [CharP R p] (m : ℕ) (hm : 2*m+1 = p) (a b c d e h : R) :
    (((C a * X^2 + C b * X + C c) * (C d * X^2 + C e * X + C h))^m).coeff (2*m)
      = Cm m (4*a*h + 4*c*d - 2*b*e) ((b^2-4*a*c)*(e^2-4*d*h)) := by
  set f : R[X] := C a * X^2 + C b * X + C c with hf
  set g : R[X] := C d * X^2 + C e * X + C h with hg
  set F : R[X][Y] := C (C a + X * C d) * Y^2 + C (C b + X * C e) * Y + C (C c + X * C h) with hF
  -- inner extraction: F is the quadratic f + T g in Y over R[T]
  have hA := central_quadratic (R := R[X]) m hm (C a + X * C d) (C b + X * C e) (C c + X * C h)
  have hD : (C b + X * C e)^2 - 4*(C a + X * C d)*(C c + X * C h)
      = C (e^2-4*d*h) * X^2 + C (-(4*a*h + 4*c*d - 2*b*e)) * X + C (b^2-4*a*c) := by
    simp only [map_sub, map_mul, map_pow, map_neg, map_add, map_ofNat]; ring
  rw [hD] at hA
  -- outer extraction after swapping the two variables
  have hS : Bivariate.swap F = Y * C g + C f := by
    simp only [hF, map_add, map_mul, map_pow, Bivariate.swap_C_C, Bivariate.swap_X,
      Bivariate.swap_Y]
    rw [hf, hg]; simp only [map_add, map_mul, map_pow]; ring_nf
  have hT : ((Bivariate.swap F)^(2*m)).coeff m = ((2*m).choose m : R[X]) * (f*g)^m := by
    rw [hS, add_pow, finsetSum_coeff]
    have : ∀ k ∈ range (2*m+1), ((Y * C g)^k * (C f)^(2*m-k) * ((2*m).choose k : R[X][Y])).coeff m
        = if m = k then ((2*m).choose k : R[X]) * g^k * f^(2*m-k) else 0 := by
      intro k _
      rw [show (Y * C g)^k * (C f)^(2*m-k) * ((2*m).choose k : R[X][Y])
          = C (((2*m).choose k : R[X]) * g^k * f^(2*m-k)) * Y^k by
            simp only [map_mul, map_pow, map_natCast]; ring, coeff_C_mul_X_pow]
    rw [sum_congr rfl this, sum_ite_eq, if_pos (by simp; omega), show 2*m-m = m by omega]; ring_nf
  have hE := coeff_swap (F^(2*m)) m (2*m)
  rw [map_pow, hT, hA] at hE
  rw [show ((2*m).choose m : R[X]) = C ((2*m).choose m : R) by simp, coeff_C_mul] at hE
  have hc : (((2*m).choose m : ℕ) : R) = ((-1)^m : ℤ) * ((1:ℕ) : R) :=
    cast_of_zmod (p := p) (by rw [show 2*m = p-1 by omega, choose_top m (by omega)]; simp)
  push_cast at hc
  rw [hc, coeff_trinomial] at hE
  have hN : Cm m (-(4*a*h + 4*c*d - 2*b*e)) ((b^2-4*a*c)*(e^2-4*d*h))
      = ∑ j ∈ range (m/2+1), (m.choose (2*j) * Nat.centralBinom j : R) *
          ((e^2-4*d*h)*(b^2-4*a*c))^j * (-(4*a*h + 4*c*d - 2*b*e))^(m-2*j) := by
    rw [Cm]; apply sum_congr rfl; intros; ring
  rw [← hN, Cm_neg] at hE
  have h1 : ((-1:R)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1:R)^m * hE - (((f*g)^m).coeff (2*m) - Cm m (4*a*h + 4*c*d - 2*b*e)
    ((b^2-4*a*c)*(e^2-4*d*h))) * h1

/-- Weighted homogeneity `C_m(λA, λ²B) = λ^m C_m(A,B)` (used for the 16- and -16c-rescalings). -/
lemma Cm_smul (m : ℕ) (l A B : R) : Cm m (l*A) (l^2*B) = l^m * Cm m A B := by
  rw [Cm, Cm, mul_sum]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [show l^m = l^(m-2*j) * (l^2)^j by rw [← pow_mul, ← pow_add]; congr 1; omega]; ring

end MO491655

end

-- Threshold
section

/-!
# Threshold identity (bridge from the discriminant to the diagonal)

`((v₀ - τc)² - 4uℓ)^m = Σ_k C(2m,k) (-c)^{2m-k} S_k τ^{2m-k}` in characteristic `p = 2m+1`,
where `S_k = Σ_j C(k,j)² (αγ)^{k-j} (βδ)^j` and `v₀ = αγ+βδ`, `u = βγ`, `ℓ = αδ`.
-/

open Polynomial Finset

namespace MO491655

variable {S : Type*} [CommRing S]

lemma coeff_lin_pow (a b : S) (k j : ℕ) :
    ((C a + C b * X)^k).coeff j = (k.choose j : S) * a^(k-j) * b^j := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have : ∀ i ∈ range (k+1), ((C b * X)^i * (C a)^(k-i) * (k.choose i : S[X])).coeff j
      = if j = i then (k.choose i : S) * a^(k-i) * b^i else 0 := by
    intro i _
    rw [show (C b * X)^i * (C a)^(k-i) * (k.choose i : S[X]) = C ((k.choose i : S) * a^(k-i) * b^i) * X^i by
      simp only [map_mul, map_pow, map_natCast]; ring, coeff_C_mul_X_pow]
  rw [sum_congr rfl this, sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

def Sk (a b c d : S) (k : ℕ) : S :=
  ∑ j ∈ range (k+1), ((k.choose j)^2 : S) * (a*c)^(k-j) * (b*d)^j

lemma coeff_prod_lin (a b c d : S) (k : ℕ) :
    (((C a + C b * X) * (C d + C c * X))^k).coeff k = Sk a b c d k := by
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Sk]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [coeff_lin_pow, coeff_lin_pow, Nat.choose_symm (by omega), show k - (k-j) = j by omega]; ring

lemma coeff_pow_add_CX (P : S[X]) (e : S) (n : ℕ) :
    ((P + C e * X)^n).coeff n = ∑ k ∈ range (n+1), (n.choose k : S) * e^(n-k) * (P^k).coeff k := by
  rw [add_pow, finsetSum_coeff]; apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show P^k * (C e * X)^(n-k) * (n.choose k : S[X]) = C ((n.choose k : S) * e^(n-k)) * P^k * X^(n-k) by
    simp only [map_mul, map_pow, map_natCast]; ring, coeff_mul_X_pow', if_pos (by omega), coeff_C_mul,
    show n - (n-k) = k by omega]

variable {p : ℕ} [Fact p.Prime] [CharP S p]

theorem tau_identity (m : ℕ) (hm : 2*m+1 = p) (a b c d e : S) :
    ((C (a*c + b*d) - X * C e)^2 - C (4*(b*c)*(a*d)))^m
      = ∑ k ∈ range (2*m+1), C (((2*m).choose k : S) * (-e)^(2*m-k) * Sk a b c d k) * X^(2*m-k) := by
  have h := central_quadratic (R := S[X]) m hm (C (b*c)) (C (a*c+b*d) - X * C e) (C (a*d))
  rw [show C (C (b*c)) * X^2 + C (C (a*c+b*d) - X * C e) * X + C (C (a*d))
      = (C (C a) + C (C b) * X) * (C (C d) + C (C c) * X) + C (-(X * C e)) * X by
        simp only [map_mul, map_add, map_sub, map_neg]; ring,
    coeff_pow_add_CX] at h
  rw [show (C (a*c+b*d) - X * C e)^2 - C (4*(b*c)*(a*d))
      = (C (a*c+b*d) - X * C e)^2 - 4 * C (b*c) * C (a*d) by simp only [map_mul, map_ofNat],
    ← h]
  apply sum_congr rfl; intro k _
  rw [coeff_prod_lin, Sk, Sk]
  simp only [map_mul, map_pow, map_natCast, map_neg, map_sum]
  rw [mul_sum, mul_sum, sum_mul]
  apply sum_congr rfl; intros; ring

end MO491655

end

-- H2Bridge
section

/-!
# Registered H2 from a single explicit weighted sum

`OMA.R_mo_491655_R1.H2` follows from `Σ_{k<p} (8k+5) N_k ≡ 0 (mod p)`, where
`N_k = Σ_j C(k,j)² ([x^k] α^{k-j} β^j)²`, `α = (1+x)(x+2)`, `β = 2(1+x)`.
-/

open Polynomial Finset

namespace MO491655

variable {F : Type*} [CommRing F]

noncomputable def α0 : F[X] := (1+X)*(X+2)
noncomputable def β0 : F[X] := 2*(1+X)

/-- The diagonal numbers `N_k` (these are `a_k(2)` in another form). -/
noncomputable def Nk (F : Type*) [CommRing F] (k : ℕ) : F :=
  ∑ j ∈ range (k+1), ((k.choose j)^2 : F) * (((α0 : F[X])^(k-j) * β0^j).coeff k)^2

lemma ext_shift (Q : F[X][X]) (j k : ℕ) :
    (((X * C X)^j * Q).coeff (j+k)).coeff (j+k) = (Q.coeff k).coeff k := by
  rw [mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', if_pos (by omega), show j + k - j = k by omega,
    coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show j + k - j = k by omega]

lemma Sk_diag (k : ℕ) :
    ((Sk ((α0 : F[X]).map C) (β0.map C) (C α0) (C β0) k).coeff k).coeff k = Nk F k := by
  rw [Sk, finsetSum_coeff, finsetSum_coeff, Nk]; apply sum_congr rfl; intro j _
  rw [show ((k.choose j : F[X][X])^2 * ((α0 : F[X]).map C * C α0)^(k-j) * ((β0 : F[X]).map C * C β0)^j)
      = C (C ((k.choose j : F)^2)) * ((α0^(k-j) * β0^j : F[X]).map C) * C (α0^(k-j) * β0^j) by
        simp only [Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, map_natCast]; ring,
    coeff_mul_C, coeff_C_mul, coeff_map]
  rw [mul_assoc, coeff_C_mul, coeff_C_mul]; ring

lemma T1 (r : F) (j k i : ℕ) (hi : i = j + k) (Q : F[X][X]) :
    ((C (C r) * ((-(X * C X : F[X][X]))^j * Q)).coeff i).coeff i = r * (-1)^j * (Q.coeff k).coeff k := by
  subst hi
  rw [show C (C r) * ((-(X * C X : F[X][X]))^j * Q) = C (C (r * (-1)^j)) * ((X * C X)^j * Q) by
    rw [neg_pow]; simp only [map_mul, map_pow, map_neg, map_one]; ring, coeff_C_mul, coeff_C_mul, ext_shift]

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The mod-p weighted sum: `W(p) = Σ_k (8k+5) N_k`, from the threshold expansion and its τ-derivative. -/
theorem W_modp (m : ℕ) (hm : 2*m+1 = p) (hm1 : 1 ≤ m) :
    (-3 * (((((α0 : F[X]).map C * C α0 + (β0 : F[X]).map C * C β0 - X * C X)^2
        - 4*((β0 : F[X]).map C * C α0)*((α0 : F[X]).map C * C β0))^m).coeff (2*m)).coeff (2*m)
      - 8 * (((((α0 : F[X]).map C * C α0 + (β0 : F[X]).map C * C β0 - X * C X)
        * (((α0 : F[X]).map C * C α0 + (β0 : F[X]).map C * C β0 - X * C X)^2
        - 4*((β0 : F[X]).map C * C α0)*((α0 : F[X]).map C * C β0))^(m-1)).coeff (2*m-1)).coeff (2*m-1)))
      = ∑ k ∈ range (2*m+1), (8*(k:F)+5) * Nk F k := by
  set a : F[X][X] := (α0 : F[X]).map C
  set b : F[X][X] := (β0 : F[X]).map C
  set c : F[X][X] := C α0
  set d : F[X][X] := C β0
  set e : F[X][X] := X * C X with he
  set v := a*c + b*d - e
  set D := v^2 - 4*(b*c)*(a*d)
  have ht := tau_identity (S := F[X][X]) m hm a b c d e
  have hE1 := congrArg (eval 1) ht
  have hE2 := congrArg (fun q => eval 1 (derivative q)) ht
  simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X, one_mul, eval_finsetSum, mul_one,
    one_pow] at hE1
  simp only [derivative_pow, derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul,
    zero_sub, mul_one, zero_add, derivative_sum, eval_mul, eval_pow, eval_sub,
    eval_C, eval_X, one_mul, eval_finsetSum, mul_one, one_pow, eval_neg,
    mul_zero, add_zero, sub_zero] at hE2
  have hmF : 2*(m:F[X][X]) + 1 = 0 := by
    exact_mod_cast (show ((2*m+1 : ℕ) : F[X][X]) = 0 by rw [hm]; exact CharP.cast_eq_zero _ p)
  have key2 : e * (v * D^(m-1)) = ∑ k ∈ range (2*m+1),
      ((2*m).choose k : F[X][X]) * (-e)^(2*m-k) * Sk a b c d k * ((2*m-k : ℕ) : F[X][X]) := by
    rw [← hE2]; linear_combination (e*v*D^(m-1)) * hmF
  have c1 : ((D^m).coeff (2*m)).coeff (2*m)
      = ∑ k ∈ range (2*m+1), ((2*m).choose k : F) * (-1)^(2*m-k) * Nk F k := by
    rw [hE1, finsetSum_coeff, finsetSum_coeff]; apply sum_congr rfl; intro k hk
    simp only [mem_range] at hk
    rw [show ((2*m).choose k : F[X][X]) * (-e)^(2*m-k) * Sk a b c d k
        = C (C ((2*m).choose k : F)) * ((-(X * C X : F[X][X]))^(2*m-k) * Sk a b c d k) by
          simp only [map_natCast, he]; ring, T1 _ _ k _ (by omega), Sk_diag]
  have c2 : (((v * D^(m-1)).coeff (2*m-1)).coeff (2*m-1))
      = ∑ k ∈ range (2*m+1), ((2*m).choose k : F) * ((2*m-k : ℕ) : F) * (-1)^(2*m-k) * Nk F k := by
    have := congrArg (fun q : F[X][X] => (q.coeff (2*m)).coeff (2*m)) key2
    rw [he, show (X * C X : F[X][X]) * (v * D^(m-1)) = C (C 1) * ((-(X * C X : F[X][X]))^0 * ((X * C X)^1 * (v * D^(m-1)))) by
      simp, T1 _ _ (2*m) _ (by omega)] at this
    have hx := ext_shift (v * D^(m-1)) 1 (2*m-1)
    rw [show 1 + (2*m-1) = 2*m by omega] at hx
    rw [hx, finsetSum_coeff, finsetSum_coeff] at this
    simp only [pow_zero, mul_one, one_mul] at this
    rw [this]; apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
    rw [show ((2*m).choose k : F[X][X]) * (-(X * C X : F[X][X]))^(2*m-k) * Sk a b c d k * ((2*m-k : ℕ) : F[X][X])
        = C (C (((2*m).choose k : F) * ((2*m-k : ℕ) : F))) * ((-(X * C X : F[X][X]))^(2*m-k) * Sk a b c d k) by
          simp only [map_natCast, map_mul]; ring, T1 _ _ k _ (by omega), Sk_diag]
  rw [c1, c2, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  have hb : ((2*m).choose k : F) = ((-1)^k : ℤ) * ((1:ℕ) : F) :=
    cast_of_zmod (p := p) (by rw [show 2*m = p-1 by omega, choose_top k (by omega)]; simp)
  have h2m : (2*(m:F)) = -1 := by
    have := congrArg (fun t : ℕ => (t : F)) hm; push_cast at this
    rw [CharP.cast_eq_zero F p] at this; linear_combination this
  push_cast at hb
  have hs : ((-1:F))^k * (-1)^(2*m-k) = 1 := by
    rw [← pow_add, show k + (2*m-k) = 2*m by omega, pow_mul]; simp
  rw [hb, Nat.cast_sub (by omega)]; push_cast
  linear_combination (-(3 + 8*(2*(m:F) - k))) * Nk F k * hs - 8 * Nk F k * h2m

end MO491655

namespace MO491655
open Polynomial Finset

noncomputable def ιp (p : ℕ) : Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial (ZMod p)) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))

lemma cast_coeff2 (p : ℕ) (P : Polynomial (Polynomial ℤ)) (k : ℕ) :
    (((P.coeff k).coeff k : ℤ) : ZMod p) = ((ιp p P).coeff k).coeff k := by
  simp [ιp, coeff_map]

/-- **Bridge for H2.** The registered statement follows from the explicit weighted sum identity. -/
theorem H2_of_core
    (hcore : ∀ p m : ℕ, p.Prime → 2*m+1 = p → (p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) →
      ∑ k ∈ range (2*m+1), (8*(k:ZMod p)+5) * Nk (ZMod p) k = 0) :
    OMA.R_mo_491655_R1.H2 := by
  intro p m hp hm hc
  haveI : Fact p.Prime := ⟨hp⟩
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  have hW := reg_W m hm1
  dsimp only at hW ⊢
  rw [hW, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [cast_coeff2, cast_coeff2, ← hcore p m hp hm hc, ← W_modp (F := ZMod p) m hm hm1]
  have h1 : ιp p Dp = ((((α0 : (ZMod p)[X]).map C * C α0 + (β0 : (ZMod p)[X]).map C * C β0 - X * C X)^2
        - 4*((β0 : (ZMod p)[X]).map C * C α0)*((α0 : (ZMod p)[X]).map C * C β0))) := by
    have c2 : (C 2 : (ZMod p)[X][X]) = 2 := map_ofNat C 2
    simp [ιp, Dp, v1, ax, bx, ay, byy, PX, PY, α0, β0, c2]
  have h2 : ιp p v1 = (α0 : (ZMod p)[X]).map C * C α0 + (β0 : (ZMod p)[X]).map C * C β0 - X * C X := by
    have c2 : (C 2 : (ZMod p)[X][X]) = 2 := map_ofNat C 2
    simp [ιp, v1, ax, bx, ay, byy, PX, PY, α0, β0, c2]
  rw [map_pow, map_mul, map_pow, h1, h2]

end MO491655

end

-- Pairing
section

/-!
# Pairing: the diagonal numbers through the pencil

`Σ_k (τz)^{2m-k} A_k(z) B_k(z) = [u^{2m}](f g)^m = C_m(4L, δ)` over `F[τ][z]`, where
`A_k = [x^k](x²+(3+2z)x+2+2z)^k`, `B_k = [y^k](zy²+(3z+2)y+2+2z)^k`, and `[z^k](A_k B_k) = N_k`.
-/

open Polynomial Finset

namespace MO491655

variable {B : Type*} [CommRing B]

lemma coeff_sum_monomials (a : ℕ → B) (n j : ℕ) :
    (∑ i ∈ range (n+1), C (a i) * X^i).coeff j = if j < n+1 then a j else 0 := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; simp [mem_range]

lemma coeff_mul_sums (a b : ℕ → B) (k : ℕ) :
    ((∑ i ∈ range (k+1), C (a i) * X^i) * (∑ l ∈ range (k+1), C (b l) * X^l)).coeff k
      = ∑ i ∈ range (k+1), a i * b (k-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [coeff_sum_monomials, coeff_sum_monomials, if_pos hi, if_pos (by omega)]

lemma coeff_mul_sums_rev (a b : ℕ → B) (n : ℕ) :
    ((∑ k ∈ range (n+1), C (a k) * X^(n-k)) * (∑ l ∈ range (n+1), C (b l) * X^l)).coeff n
      = ∑ k ∈ range (n+1), a k * b k := by
  have e : ∑ k ∈ range (n+1), C (a k) * X^(n-k) = ∑ i ∈ range (n+1), C (a (n-i)) * X^i := by
    rw [← sum_range_reflect]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  rw [e, coeff_mul_sums, ← sum_range_reflect]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]

lemma coeff_add_smul_pow (P Q : B[X]) (t : B) (k n : ℕ) :
    ((P + C t * Q)^k).coeff n = ∑ i ∈ range (k+1), (k.choose i : B) * t^i * (P^(k-i) * Q^i).coeff n := by
  rw [add_comm, add_pow, finsetSum_coeff]; apply sum_congr rfl; intro i _
  rw [show (C t * Q)^i * P^(k-i) * (k.choose i : B[X]) = C ((k.choose i : B) * t^i) * (P^(k-i) * Q^i) by
    simp only [map_mul, map_pow, map_natCast]; ring, coeff_C_mul]

variable {p : ℕ} [Fact p.Prime] [CharP B p]

lemma quad_expand (m : ℕ) (hm : 2*m+1 = p) (r s u : B) :
    ((r - u)^2 - 4*s)^m = ∑ k ∈ range (2*m+1),
      ((2*m).choose k : B) * (-u)^(2*m-k) * ((X^2 + C r * X + C s)^k).coeff k := by
  have h := central_quadratic (R := B) m hm 1 (r - u) s
  rw [show C 1 * X^2 + C (r - u) * X + C s = (X^2 + C r * X + C s) + C (-u) * X by
    simp only [map_one, map_sub, map_neg]; ring, coeff_pow_add_CX, mul_one] at h
  exact h.symm

lemma quad_expand2 (m : ℕ) (hm : 2*m+1 = p) (q r s u c : B) :
    ((u*r - c)^2 - 4*(u*q)*(u*s))^m = ∑ k ∈ range (2*m+1),
      ((2*m).choose k : B) * (-c)^(2*m-k) * u^k * ((C q * X^2 + C r * X + C s)^k).coeff k := by
  have h := central_quadratic (R := B) m hm (u*q) (u*r - c) (u*s)
  rw [show C (u*q) * X^2 + C (u*r - c) * X + C (u*s) = C u * (C q * X^2 + C r * X + C s) + C (-c) * X by
    simp only [map_mul, map_sub, map_neg]; ring, coeff_pow_add_CX] at h
  rw [← h]; apply sum_congr rfl; intro k _
  rw [mul_pow, ← C_pow, coeff_C_mul]; ring

section Concrete
variable {F : Type*} [CommRing F]

/-- Coordinates on `E₁ = F[τ][z]`: `z = X`, `τ = C X`. -/
noncomputable abbrev zz : F[X][X] := X
noncomputable abbrev tt : F[X][X] := C X

noncomputable def Axk (F : Type*) [CommRing F] (k : ℕ) : F[X][X] :=
  ((X^2 + C (3 + 2*zz) * X + C (2 + 2*zz) : (F[X][X])[X])^k).coeff k
noncomputable def Ayk (F : Type*) [CommRing F] (k : ℕ) : F[X][X] :=
  ((C zz * X^2 + C (3*zz + 2) * X + C (2 + 2*zz) : (F[X][X])[X])^k).coeff k

lemma coeff_map_C_pow (P : B[X]) (k : ℕ) : ((P.map (C : B →+* B[X]))^k).coeff k = C ((P^k).coeff k) := by
  rw [← Polynomial.map_pow, coeff_map]

omit [Fact p.Prime] in
lemma nf_f (r s : F[X][X]) :
    (C 1 * X^2 + C (-2*r) * X + C (r^2-4*s) : (F[X][X])[X]) = (C r - X)^2 - 4 * C s := by
  simp only [map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]; ring

omit [Fact p.Prime] in
lemma nf_g (s r' c q : F[X][X]) :
    (C (r'^2-4*q*s) * X^2 + C (-2*r'*c) * X + C (c^2) : (F[X][X])[X])
      = (X * C r' - C c)^2 - 4*(X * C q)*(X * C s) := by
  simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]; ring

variable [CharP F p]

/-- **Pairing identity**: `Σ_k (τz)^{2m-k} A_k B_k = C_m(4L, δ)` (pencil applied to the two
central-quadratic generating functions). -/
theorem pairing (m : ℕ) (hm : 2*m+1 = p) :
    let r : F[X][X] := 3 + 2*zz
    let s : F[X][X] := 2 + 2*zz
    let r' : F[X][X] := 3*zz + 2
    let c : F[X][X] := tt * zz
    ∑ k ∈ range (2*m+1), c^(2*m-k) * Axk F k * Ayk F k
      = Cm m (4*1*c^2 + 4*(r^2-4*s)*(r'^2-4*zz*s) - 2*(-2*r)*(-2*r'*c))
          (((-2*r)^2 - 4*1*(r^2-4*s)) * ((-2*r'*c)^2 - 4*(r'^2-4*zz*s)*c^2)) := by
  intro r s r' c
  have hP := pencil (R := F[X][X]) (p := p) m hm 1 (-2*r) (r^2-4*s) (r'^2-4*zz*s) (-2*r'*c) (c^2)
  rw [← hP]
  have hf := quad_expand (B := (F[X][X])[X]) m hm (C r) (C s) X
  have hg := quad_expand2 (B := (F[X][X])[X]) m hm (C zz) (C r') (C s) X (C c)
  rw [show ((C 1 * X^2 + C (-2*r) * X + C (r^2-4*s)) * (C (r'^2-4*zz*s) * X^2 + C (-2*r'*c) * X + C (c^2)))^m
      = ((C r - X)^2 - 4 * C s)^m * ((X * C r' - C c)^2 - 4*(X * C zz)*(X * C s))^m by
        rw [nf_f, nf_g]; exact mul_pow (M := (F[X][X])[X]) _ _ _,
    hf, hg]
  have e1 : ∀ k, ((X^2 + C (C r) * X + C (C s) : ((F[X][X])[X])[X])^k).coeff k = C (Axk F k) := by
    intro k
    rw [show (X^2 + C (C r) * X + C (C s) : ((F[X][X])[X])[X])
        = (X^2 + C r * X + C s : (F[X][X])[X]).map C by simp, coeff_map_C_pow]; rfl
  have e2 : ∀ k, ((C (C zz) * X^2 + C (C r') * X + C (C s) : ((F[X][X])[X])[X])^k).coeff k = C (Ayk F k) := by
    intro k
    rw [show (C (C zz) * X^2 + C (C r') * X + C (C s) : ((F[X][X])[X])[X])
        = (C zz * X^2 + C r' * X + C s : (F[X][X])[X]).map C by simp, coeff_map_C_pow]; rfl
  simp only [e1, e2]
  rw [show ∑ k ∈ range (2*m+1), ((2*m).choose k : (F[X][X])[X]) * (-X)^(2*m-k) * C (Axk F k)
      = ∑ k ∈ range (2*m+1), C (((2*m).choose k : F[X][X]) * (-1)^(2*m-k) * Axk F k) * X^(2*m-k) by
        apply sum_congr rfl; intros; simp only [map_mul, map_pow, map_neg, map_one,
          map_natCast]; ring,
    show ∑ k ∈ range (2*m+1), ((2*m).choose k : (F[X][X])[X]) * (-C c)^(2*m-k) * X^k * C (Ayk F k)
      = ∑ k ∈ range (2*m+1), C (((2*m).choose k : F[X][X]) * (-c)^(2*m-k) * Ayk F k) * X^k by
        apply sum_congr rfl; intros; simp only [map_mul, map_pow, map_neg, map_natCast]; ring,
    coeff_mul_sums_rev]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  have hb : ((2*m).choose k : F[X][X]) = (-1)^k := by
    have := cast_of_zmod (R := F[X][X]) (p := p) (u := (2*m).choose k) (v := 1) (w := (-1)^k)
      (by rw [show 2*m = p-1 by omega, choose_top k (by omega)]; simp)
    simpa using this
  rw [hb, neg_pow c]
  have sq1 : ∀ j : ℕ, ((-1 : F[X][X])^j)^2 = 1 := fun j => by
    rw [← pow_mul]; exact Even.neg_one_pow (α := F[X][X]) (n := j*2) ⟨j, by ring⟩
  have : ((-1 : F[X][X])^k)^2 * ((-1)^(2*m-k))^2 = 1 := by rw [sq1, sq1, one_mul]
  linear_combination (-(c^(2*m-k) * Axk F k * Ayk F k)) * this

end Concrete

end MO491655

end

-- Diagonal
section

/-! # `[z^k](A_k B_k) = N_k` and the threshold polynomial `G(τ) = [z^{2m}] C_m(4L, δ)` -/

open Polynomial Finset

namespace MO491655

variable {F : Type*} [CommRing F]

noncomputable abbrev ρ : F →+* F[X][X] := (C : F[X] →+* F[X][X]).comp (C : F →+* F[X])

noncomputable def Xki (F : Type*) [CommRing F] (k i : ℕ) : F := (((α0 : F[X])^(k-i) * β0^i)).coeff k

lemma Axk_eq (k : ℕ) : Axk F k = ∑ i ∈ range (k+1), C (C ((k.choose i : F) * Xki F k i)) * X^i := by
  rw [Axk, show (X^2 + C (3 + 2*zz) * X + C (2 + 2*zz) : (F[X][X])[X])
      = (α0 : F[X]).map ρ + C zz * (β0 : F[X]).map ρ by
        simp [α0, β0, map_ofNat]; ring, coeff_add_smul_pow]
  apply sum_congr rfl; intro i _
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map, Xki]
  simp only [ρ, RingHom.coe_comp, Function.comp_apply, map_mul, map_natCast]; ring

lemma Ayk_eq (k : ℕ) : Ayk F k = ∑ l ∈ range (k+1), C (C ((k.choose l : F) * Xki F k (k-l))) * X^l := by
  rw [Ayk, show (C zz * X^2 + C (3*zz + 2) * X + C (2 + 2*zz) : (F[X][X])[X])
      = (β0 : F[X]).map ρ + C zz * (α0 : F[X]).map ρ by
        simp [α0, β0, map_ofNat]; ring, coeff_add_smul_pow]
  apply sum_congr rfl; intro l hl; simp only [mem_range] at hl
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map, Xki,
    show k - (k - l) = l by omega, mul_comm ((β0 : F[X])^(k-l))]
  simp only [ρ, RingHom.coe_comp, Function.comp_apply, map_mul, map_natCast]; ring

lemma diag_AB (k : ℕ) : (Axk F k * Ayk F k).coeff k = C (Nk F k) := by
  rw [Axk_eq, Ayk_eq, coeff_mul_sums, Nk, map_sum]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show k - (k - i) = i by omega, Nat.choose_symm (by omega : i ≤ k)]
  simp only [Xki, map_mul, map_pow, map_natCast]; ring

/-- The threshold polynomial `G(τ) = Σ_{k≤2m} N_k τ^{2m-k}`. -/
noncomputable def Gt (F : Type*) [CommRing F] (m : ℕ) : F[X] :=
  ∑ k ∈ range (2*m+1), C (Nk F k) * X^(2*m-k)

variable {p : ℕ} [Fact p.Prime] [CharP F p]

theorem Gt_eq_pencil (m : ℕ) (hm : 2*m+1 = p) :
    let r : F[X][X] := 3 + 2*zz
    let s : F[X][X] := 2 + 2*zz
    let r' : F[X][X] := 3*zz + 2
    let c : F[X][X] := tt * zz
    Gt F m = (Cm m (4*1*c^2 + 4*(r^2-4*s)*(r'^2-4*zz*s) - 2*(-2*r)*(-2*r'*c))
          (((-2*r)^2 - 4*1*(r^2-4*s)) * ((-2*r'*c)^2 - 4*(r'^2-4*zz*s)*c^2))).coeff (2*m) := by
  intro r s r' c
  rw [← pairing (F := F) m hm, finsetSum_coeff, Gt]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show c^(2*m-k) * Axk F k * Ayk F k = C (X^(2*m-k)) * (Axk F k * Ayk F k * X^(2*m-k)) by
      simp only [c, tt, zz, map_pow]; ring,
    coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), show 2*m - (2*m-k) = k by omega, diag_AB]
  ring

end MO491655

end

-- WExtract
section

/-!
# Outer extraction: `[z^{2m}] C_m(4L, δ) = [w^m] (w-4)^m K(w)`

With `w = z + 2 + z⁻¹`: `4L = z²·4L̃(w)`, `δ = z⁴·δ̃(w)`, so by homogeneity
`C_m(4L,δ) = z^{2m} K(w)`, `K = C_m(4L̃, δ̃)`; then `CT_z w^k = C(2k,k) = [w^m](w-4)^m w^k` for `k ≤ 2m`.
-/

open Polynomial Finset

namespace MO491655

variable {R : Type*} [CommRing R]

lemma Cm_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (A B : R) :
    f (Cm m A B) = Cm m (f A) (f B) := by
  simp [Cm, map_sum, map_mul, map_pow, map_natCast]

lemma Cm_natDegree_le (m : ℕ) (A B : R[X]) (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 1) :
    (Cm m A B).natDegree ≤ 2*m := by
  apply natDegree_sum_le_of_forall_le; intro j hj; simp only [mem_range] at hj
  have h1 : ((m.choose (2*j) * Nat.centralBinom j : ℕ) : R[X]).natDegree ≤ 0 := by
    rw [natDegree_natCast]
  have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h1 (natDegree_pow_le_of_le (m-2*j) hA))
    (natDegree_pow_le_of_le j hB)
  push_cast at this
  calc _ ≤ 0 + 2*(m-2*j) + 1*j := by simpa [mul_comm] using this
    _ ≤ 2*m := by omega

/-- `w = z + 2 + z⁻¹` in Laurent polynomials. -/
noncomputable abbrev wL : LaurentPolynomial R := LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)

lemma wL_pow (k : ℕ) : (wL : LaurentPolynomial R)^k
    = LaurentPolynomial.T (-(k:ℤ)) * toLaurent ((1 + X : R[X])^(2*k)) := by
  have hw : (wL : LaurentPolynomial R) = LaurentPolynomial.T (-1) * toLaurent ((1 + X : R[X])^2) := by
    have hu : (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    simp only [map_pow, map_add, map_one, Polynomial.toLaurent_X]
    linear_combination (-(LaurentPolynomial.T 1 : LaurentPolynomial R) - 2) * hu
  rw [hw, mul_pow, LaurentPolynomial.T_pow, ← map_pow, ← pow_mul, mul_comm 2 k]; congr 2; ring

lemma ct_wL_pow (k : ℕ) : ((wL : LaurentPolynomial R)^k).coeff 0 = (Nat.centralBinom k : R) := by
  rw [wL_pow, coeff_T_mul, zero_sub, neg_neg, toLaurent_coeff_nat, coeff_one_add_X_pow,
    Nat.centralBinom_eq_two_mul_choose]

variable {p : ℕ} [Fact p.Prime] [CharP R p]

lemma centralBinom_vanish (m : ℕ) (hm : 2*m+1 = p) (k : ℕ) (hk1 : m < k) (hk2 : k < p) :
    (Nat.centralBinom k : ZMod p) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hc := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hz := cast_ne (p:=p) (k:=k+1) hk2 (by omega)
    push_cast at hc
    apply (mul_eq_zero.mp _).resolve_left hz
    push_cast; rw [hc]
    rcases Nat.lt_or_ge m k with h | h
    · rw [ih h (by omega)]; ring
    · have : k = m := by omega
      subst this
      have : (2*(k:ZMod p)+1) = 0 := by
        have := congrArg (fun t:ℕ => (t:ZMod p)) hm; push_cast at this; rw [this]; exact ZMod.natCast_self p
      rw [this]; ring

/-- `CT_z K(w) = [w^m](w-4)^m K(w)` for `deg K ≤ 2m`. -/
theorem ct_w (m : ℕ) (hm : 2*m+1 = p) (K : R[X]) (hK : K.natDegree ≤ 2*m) :
    (Polynomial.eval₂ LaurentPolynomial.C wL K).coeff 0 = ((X - C 4)^m * K).coeff m := by
  rw [eval₂_eq_sum_range' _ (show K.natDegree < 2*m+1 by omega)]
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  simp only [coeff_C_mul', ct_wL_pow]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show 2*m+1 = (m+1) + m by omega, sum_range_add]
  rw [show ∑ x ∈ range m, K.coeff (m+1+x) * (Nat.centralBinom (m+1+x) : R) = 0 by
    apply sum_eq_zero; intro x hx; simp only [mem_range] at hx
    have := cast_of_zmod (R := R) (p := p) (u := Nat.centralBinom (m+1+x)) (v := 0) (w := 0)
      (by rw [centralBinom_vanish m hm _ (by omega) (by omega)]; simp)
    simp at this; rw [this, mul_zero], add_zero]
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  simp only [Nat.succ_eq_add_one]
  rw [show m + 1 - 1 - i = m - i by omega, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  have := cast_of_zmod (R := R) (p := p) (u := Nat.centralBinom (m-i)) (v := m.choose (m-i))
    (w := (-4)^(m-i)) (by rw [central_half m hm _ (by omega)]; push_cast; ring)
  rw [this, Nat.choose_symm (by omega)]; push_cast; ring

section Compose
variable {F : Type*} [CommRing F] [CharP F p]

/-- `K_τ(w) = C_m(4(4w²+4(1-3τ)w+(τ-1)²), 1024τ²w)` over `F[τ]`. -/
noncomputable def Kt (F : Type*) [CommRing F] (m : ℕ) : (F[X])[X] :=
  Cm m (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2)) (1024*(C X)^2*X)

theorem Gt_eq_K (m : ℕ) (hm : 2*m+1 = p) : Gt F m = ((X - C 4)^m * Kt F m).coeff m := by
  rw [Gt_eq_pencil (F := F) m hm]
  set ψ : (F[X])[X] →+* LaurentPolynomial F[X] := eval₂RingHom LaurentPolynomial.C wL
  set Z : LaurentPolynomial F[X] := LaurentPolynomial.T 1
  have hu : Z * LaurentPolynomial.T (-1) = 1 := by simp only [Z, ← LaurentPolynomial.T_add]; norm_num
  have hw : Z * wL = (1 + Z)^2 := by simp only [wL]; linear_combination hu
  have hψX : ψ X = wL := by simp [ψ]
  have hψC : ∀ a, ψ (C a) = LaurentPolynomial.C a := fun a => by simp [ψ]
  have hz : toLaurent (zz : F[X][X]) = Z := Polynomial.toLaurent_X
  have ht : toLaurent (tt : F[X][X]) = LaurentPolynomial.C X := Polynomial.toLaurent_C _
  set τ : LaurentPolynomial F[X] := LaurentPolynomial.C X
  have hA : toLaurent ((4*1*(tt*zz)^2 + 4*((3+2*zz)^2-4*(2+2*zz))*((3*zz+2)^2-4*zz*(2+2*zz))
      - 2*(-2*(3+2*zz))*(-2*(3*zz+2)*(tt*zz))) : F[X][X])
      = Z^2 * ψ (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2)) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg, hz, ht, hψX, hψC]
    linear_combination (-(16*(Z*wL + (1+Z)^2) + 16*(1 - 3*τ)*Z)) * hw
  have hδ : toLaurent ((((-2*(3+2*zz))^2 - 4*1*((3+2*zz)^2-4*(2+2*zz)))
      * ((-2*(3*zz+2)*(tt*zz))^2 - 4*((3*zz+2)^2-4*zz*(2+2*zz))*(tt*zz)^2)) : F[X][X])
      = (Z^2)^2 * ψ (1024*(C X)^2*X) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg, hz, ht, hψX, hψC]
    linear_combination (-1024*τ^2*Z^3) * hw
  rw [← toLaurent_coeff_nat, Cm_map, hA, hδ, Cm_smul, ← Cm_map, ← pow_mul, LaurentPolynomial.T_pow,
    coeff_T_mul]
  rw [show ((2*m : ℕ) : ℤ) - ((2*m : ℕ) : ℤ) * 1 = 0 by ring]
  exact ct_w m hm (Kt F m) (Cm_natDegree_le m _ _ (by compute_degree!) (by compute_degree!))

end Compose

end MO491655

end

-- Directions
section

/-!
# Directional reduction of the H2 core (dual numbers instead of multivariable calculus)

`R(a,b,c) = [w^m](w-4)^m C_m(w²+aw+c, bw)` is natural in the coefficient ring. Evaluating it over
square-zero extensions with one or two infinitesimals gives, with `H = R(-2,4,0)`,
`D_S = ∂ along (a,a²)`, `D_F = ∂ along (h-4,h²)` at the base point:
`Σ_{k<p} (8k+5) N_k = -(3H - 20 D_S - 4 D_F)`.
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

noncomputable def Rf {A : Type*} [CommRing A] (m : ℕ) (a b c : A) : A :=
  ((X - C 4)^m * Cm m (X^2 + C a * X + C c) (C b * X)).coeff m

lemma Rf_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ) (a b c : A) :
    f (Rf m a b c) = Rf m (f a) (f b) (f c) := by
  have h4 : f 4 = 4 := map_ofNat f 4
  rw [Rf, Rf, ← coeff_map, Polynomial.map_mul, ← coe_mapRingHom, Cm_map]
  simp [h4]

section Dual
variable {F : Type*} [Field F]

abbrev D1 (F : Type*) [Field F] := TrivSqZeroExt F F
abbrev D2 (F : Type*) [Field F] := TrivSqZeroExt F (F × F)

/-- Base value and the two directional derivatives. -/
noncomputable def Hv (F : Type*) [Field F] (m : ℕ) : F := Rf m (-2) 4 0
noncomputable def DS (F : Type*) [Field F] (m : ℕ) : F :=
  (Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr (-4)) 0).snd
noncomputable def DF (F : Type*) [Field F] (m : ℕ) : F :=
  (Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr 4) 0).snd

lemma threshold_dir (m : ℕ) (h2 : (2:F) ≠ 0) :
    (Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0).snd = -(5/2) * DS F m - (1/2) * DF F m := by
  let L : (F × F) →ₗ[F] F := -(5/2 : F) • LinearMap.fst F F F - (1/2 : F) • LinearMap.snd F F F
  let σ := (TrivSqZeroExt.map L).toRingHom
  let π1 := (TrivSqZeroExt.map (LinearMap.fst F F F)).toRingHom
  let π2 := (TrivSqZeroExt.map (LinearMap.snd F F F)).toRingHom
  set y := Rf (A := D2 F) m (inl (-2) + inr (1,1)) (inl 4 + inr (-4,4)) 0
  have hσ : σ y = Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0 := by
    have hh : (2:F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    rw [Rf_map]; congr 1
    · ext
      · simp [σ]
      · simp [σ, L, div_eq_mul_inv]; linear_combination (-3:F) * hh
    · ext
      · simp [σ]
      · simp [σ, L, div_eq_mul_inv]; linear_combination (8:F) * hh
    · simp
  have h1 : π1 y = Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr (-4)) 0 := by
    rw [Rf_map]; simp [π1]
  have h2' : π2 y = Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr 4) 0 := by
    rw [Rf_map]; simp [π2]
  rw [← hσ, DS, DF, ← h1, ← h2']
  simp [σ, π1, π2, L]

end Dual

section Taylor
variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
@[simp] lemma fst_ofNat' (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : TrivSqZeroExt F F).fst = OfNat.ofNat n := rfl
omit [Fact p.Prime] [CharP F p] in
@[simp] lemma snd_ofNat' (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : TrivSqZeroExt F F).snd = 0 := rfl

omit [Fact p.Prime] [CharP F p] in
lemma eps_pow (n : ℕ) : (inl 1 + inr 1 : D1 F)^n = inl 1 + inr (n:F) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp; ring

/-- `G(τ) = 16^m R(1-3τ, 4τ², (τ-1)²/4)`. -/
lemma Gt_eq_Rf (m : ℕ) (hm : 2*m+1 = p) (h4 : (4:F) ≠ 0) :
    Gt F m = C ((16:F)^m) * Rf m (1 - 3*X) (4*X^2) (C 4⁻¹ * (X-1)^2) := by
  have hi : (4:F) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
  rw [Gt_eq_K (F := F) m hm, Kt, Rf, ← coeff_C_mul]
  have hA : (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2) : F[X][X])
      = 16 * (X^2 + C (1 - 3*X) * X + C (C 4⁻¹ * (X-1)^2)) := by
    have : (C (C (4:F)⁻¹) : F[X][X]) * 4 = 1 := by
      rw [show (4 : F[X][X]) = C (C 4) by rw [map_ofNat C, map_ofNat C], ← C_mul, ← C_mul, mul_comm, hi]; simp
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat]
    linear_combination (-4 * (C X - 1)^2) * this
  have hB : (1024*(C X)^2*X : F[X][X]) = 16^2 * (C (4*X^2) * X) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  have hC : (C (C ((16:F)^m)) : F[X][X]) = 16^m := by
    rw [map_pow, map_pow, map_ofNat C, map_ofNat C]
  rw [hA, hB, Cm_smul, hC, ← mul_assoc, mul_comm _ ((16:F[X][X])^m), mul_assoc]

/-- Core reduction: the two directional identities imply the H2 core. -/
theorem core_of_dirs (m : ℕ) (hm : 2*m+1 = p) (h2 : (2:F) ≠ 0) (h5 : (5:F) ≠ 0)
    (hF : 5 * DF F m = - Hv F m) (hS : 100 * DS F m = 19 * Hv F m) :
    ∑ k ∈ range (2*m+1), (8*(k:F)+5) * Nk F k = 0 := by
  have h4 : (4:F) ≠ 0 := by
    have : (4:F) = 2*2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  let φ : F[X] →+* D1 F := eval₂RingHom (inlHom F F) (inl 1 + inr 1)
  have hG := congrArg φ (Gt_eq_Rf (F := F) m hm h4)
  rw [map_mul, Rf_map] at hG
  have ha : φ (1 - 3*X) = inl (-2) + inr (-3) := by ext <;> simp [φ] <;> norm_num
  have hb : φ (4*X^2) = inl 4 + inr 8 := by
    simp only [φ, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_ofNat]
    ext <;> simp <;> norm_num
  have hX1 : φ (X - 1) = inr 1 := by ext <;> simp [φ]
  have hc : φ (C 4⁻¹ * (X-1)^2) = 0 := by
    rw [map_mul, map_pow, hX1, pow_two, inr_mul_inr]; simp
  rw [ha, hb, hc] at hG
  set y := Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0 with hy
  have hy1 : y.fst = Hv F m := by
    have := Rf_map (A := D1 F) (fstHom F F F).toRingHom m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply] at this
    rw [this, Hv]; simp
  have hy2 : y.snd = -(5/2) * DS F m - (1/2) * DF F m := threshold_dir m h2
  have hφC : ∀ a : F, φ (C a) = inl a := fun a => by simp [φ]
  have hφX : φ X = inl 1 + inr 1 := by simp [φ]
  have hfst := congrArg TrivSqZeroExt.fst hG
  have hsnd := congrArg TrivSqZeroExt.snd hG
  simp only [Gt, map_sum, map_mul, map_pow, hφC, hφX, eps_pow, fst_sum, snd_sum, fst_mul, snd_mul,
    fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero, mul_one,
    hy1, hy2] at hfst hsnd
  have hcast : (2*(m:F)+1) = 0 := by
    have := CharP.cast_eq_zero F p; rw [← hm] at this; push_cast at this; exact this
  have hsum : ∑ k ∈ range (2*m+1), (8*(k:F)+5) * Nk F k
      = -3 * ∑ i ∈ range (2*m+1), Nk F i - 8 * ∑ i ∈ range (2*m+1), Nk F i * ((2*m-i : ℕ) : F) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
    rw [Nat.cast_sub (by omega)]; push_cast
    linear_combination (8 * Nk F k) * hcast
  have hh : (2:F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  apply mul_left_cancel₀ h5
  simp only [fst_pow, snd_pow, fst_inl, snd_inl, smul_zero, zero_mul, add_zero] at hfst hsnd
  rw [hsum, hsnd, hfst]
  linear_combination (16:F)^m * hS + 4 * (16:F)^m * hF
    + (100 * (16:F)^m * DS F m + 20 * (16:F)^m * DF F m) * hh

end Taylor

/-- **H2 reduced to two directional identities** for `R` at `(-2,4,0)` over `ZMod p`. -/
theorem H2_of_dirs
    (hdir : ∀ p m : ℕ, [Fact p.Prime] → 2*m+1 = p → (p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) →
      5 * DF (ZMod p) m = - Hv (ZMod p) m ∧ 100 * DS (ZMod p) m = 19 * Hv (ZMod p) m) :
    OMA.R_mo_491655_R1.H2 := by
  apply H2_of_core
  intro p m hp hm hc
  haveI : Fact p.Prime := ⟨hp⟩
  have hne : ∀ q : ℕ, q.Prime → q ≠ p → ((q:ℕ) : ZMod p) ≠ 0 := by
    intro q hq hqp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := hne 2 Nat.prime_two (by omega); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := hne 5 (by norm_num) (by omega); simpa using this
  obtain ⟨hF, hS⟩ := hdir p m hm hc
  exact core_of_dirs m hm h2 h5 hF hS

end MO491655

end

-- Legendre
section

/-!
# Finite Legendre/Clausen square in characteristic `p = 2m+1`

`A(x) = Σ C(m,2j) C(2j,j) (x/4)^j` (so `Cm m 1 B = A(4B)`) and `W(z) = Σ C(m,j)² C(m,2j) z^j` satisfy
`A(x)² = W(4x(1-x))` in `K[X]`. Proof: coefficient recurrences ⇒ θ-ODEs; `A²` satisfies the symmetric
square `L₃`; `L₃(W∘z) = (1-2x)·(L_W W)∘z` (fixed identity); uniqueness at `x = 0` (indicial `8n³`).
-/

open Polynomial Finset

namespace MO491655

variable {K : Type*} [Field K]

noncomputable def th (P : K[X]) : K[X] := X * derivative P

lemma coeff_th (P : K[X]) (n : ℕ) : (th P).coeff n = n * P.coeff n := by
  rcases n with _ | n
  · simp [th]
  · rw [th, coeff_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_sum_mono (c : ℕ → K) (N n : ℕ) (hc : ∀ j, N ≤ j → c j = 0) :
    (∑ j ∈ range N, C (c j) * X^j).coeff n = c n := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h; exact (hc n h).symm

lemma th2_eq (P : K[X]) : th (th P) = X * derivative P + X^2 * derivative (derivative P) := by
  simp only [th, derivative_mul, derivative_X]; ring
lemma th3_eq (P : K[X]) : th (th (th P)) = X * derivative P + 3 * X^2 * derivative (derivative P)
    + X^3 * derivative (derivative (derivative P)) := by
  rw [th, th2_eq]; simp only [derivative_mul, derivative_add, derivative_X, derivative_X_pow]
  simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring

/-- Symmetric square of the Legendre operator (cleared, divided by 32). -/
noncomputable def L3op (Y : K[X]) : K[X] :=
  8 * X^2 * (1 - X)^2 * derivative (derivative (derivative Y))
  + 24 * X * (1 - X) * (1 - 2*X) * derivative (derivative Y)
  + (8 * (1 - 2*X)^2 - 22 * X * (1 - X)) * derivative Y - 3 * (1 - 2*X) * Y

lemma L3op_sub (P Q : K[X]) : L3op (P - Q) = L3op P - L3op Q := by
  simp only [L3op, derivative_sub]; ring

/-- `L₃ = x⁻¹(8θ³ + x(-16θ³-24θ²-14θ-3) + x²(8θ³+24θ²+22θ+6))`. -/
lemma X_mul_L3op (E : K[X]) : X * L3op E = 8 * th (th (th E))
    + X * (-16 * th (th (th E)) - 24 * th (th E) - 14 * th E - 3 * E)
    + X^2 * (8 * th (th (th E)) + 24 * th (th E) + 22 * th E + 6 * E) := by
  rw [th3_eq, th2_eq, L3op, th]; ring


/-- Legendre operator in D-form. -/
noncomputable def E2op (A : K[X]) : K[X] :=
  16 * X * (1 - X) * derivative (derivative A) + 16 * (1 - 2*X) * derivative A - 3 * A
/-- Third-order operator annihilating `W`, in D-form. -/
noncomputable def EWop (W : K[X]) : K[X] :=
  32 * X^2 * (1 - X) * derivative (derivative (derivative W))
  + (96 * X - 144 * X^2) * derivative (derivative W) + (32 - 102 * X) * derivative W - 3 * W

/-- Symmetric square. -/
lemma L3op_sq (A : K[X]) : L3op (A^2) = (3 * X * (1 - X) * derivative A + (1 - 2*X) * A) * E2op A
    + X * (1 - X) * A * derivative (E2op A) := by
  rw [sq]
  simp only [L3op, E2op, derivative_mul, derivative_pow, derivative_sub, derivative_add, derivative_X,
    derivative_one, map_ofNat, derivative_ofNat]
  ring

/-- Pull-back along `z = 4x - 4x²`. -/
lemma L3op_comp (W : K[X]) : L3op (W.comp (4 * X - 4 * X^2)) =
    (1 - 2*X) * (EWop W).comp (4 * X - 4 * X^2) := by
  set z : K[X] := 4 * X - 4 * X^2 with hzdef
  have d1 : derivative z = 4 - 8 * X := by
    rw [hzdef, derivative_sub, derivative_mul, derivative_mul, derivative_X_sq]
    simp only [derivative_ofNat, derivative_X]; rw [show (C 2 : K[X]) = 2 from map_ofNat C 2]; ring
  have d2 : derivative (4 - 8 * X : K[X]) = -8 := by
    rw [derivative_sub, derivative_mul]; simp
  have d3 : derivative (-8 : K[X]) = 0 := by rw [derivative_neg]; simp
  have hc : ∀ Q : K[X], derivative (Q.comp z) = (4 - 8 * X) * (derivative Q).comp z := by
    intro Q; rw [derivative_comp, d1]
  have y1 := hc W
  have y2 : derivative (derivative (W.comp z)) = -8 * (derivative W).comp z
      + (4 - 8 * X)^2 * (derivative (derivative W)).comp z := by
    rw [y1, derivative_mul, d2, hc]; ring
  have y3 : derivative (derivative (derivative (W.comp z))) = -24 * (4 - 8 * X) * (derivative (derivative W)).comp z
      + (4 - 8 * X)^3 * (derivative (derivative (derivative W))).comp z := by
    rw [y2, derivative_add, derivative_mul, derivative_mul, derivative_pow, d2, hc, hc]
    simp only [derivative_neg, derivative_ofNat, neg_zero, zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]; ring
  rw [L3op, y3, y2, y1, EWop]
  simp only [mul_comp, add_comp, sub_comp, pow_comp, ofNat_comp, one_comp]
  rw [show (X : K[X]).comp z = z from X_comp, hzdef]; ring

lemma X_mul_cancel {P Q : K[X]} (h : X * P = X * Q) : P = Q := mul_left_cancel₀ X_ne_zero h

lemma L3_unique {p : ℕ} [Fact p.Prime] [CharP K p] (h2 : (2:K) ≠ 0) (E : K[X])
    (hdeg : E.natDegree < p) (h0 : E.coeff 0 = 0) (hL : L3op E = 0) : E = 0 := by
  have key := X_mul_L3op E
  rw [hL, mul_zero] at key
  have hall : ∀ n, E.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n p with hnp | hnp
      · rcases n with _ | n
        · exact h0
        · have hc := congrArg (fun q => q.coeff (n+1)) key
          simp only [coeff_zero, coeff_add, coeff_X_mul, show (8 : K[X]) = C 8 from rfl,
            show (16 : K[X]) = C 16 from rfl, show (24 : K[X]) = C 24 from rfl,
            show (14 : K[X]) = C 14 from rfl, show (3 : K[X]) = C 3 from rfl,
            show (22 : K[X]) = C 22 from rfl, show (6 : K[X]) = C 6 from rfl, coeff_C_mul, coeff_sub,
            coeff_th, ← C_neg, ih n (by omega)] at hc
          rcases n with _ | k
          · simp [coeff_X_pow_mul'] at hc
            have : (8:K) ≠ 0 := by rw [show (8:K) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
            exact hc.resolve_left this
          · rw [show k + 1 + 1 = k + 2 by ring, coeff_X_pow_mul', if_pos (by omega),
              show k + 2 - 2 = k by omega] at hc
            simp only [coeff_add, coeff_C_mul, coeff_th, ih k (by omega)] at hc
            have hn : ((k+2 : ℕ) : K) ≠ 0 := by
              rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd
              exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
            have h8 : (8:K) ≠ 0 := by rw [show (8:K) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
            have : (8 * ((k+2:ℕ):K)^3) * E.coeff (k+2) = 0 := by push_cast at hc ⊢; linear_combination -hc
            exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h8 (pow_ne_zero _ hn))
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  ext n; simp [hall n]

section CharP
variable {p m : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- `a_j = C(m,2j) C(2j,j) 4^{-j}`. -/
noncomputable def aS (K : Type*) [Field K] (m j : ℕ) : K := (m.choose (2*j) * Nat.centralBinom j : K) * (4:K)⁻¹^j
/-- `w_j = C(m,j)² C(m,2j)`. -/
noncomputable def wS (K : Type*) [Field K] (m j : ℕ) : K := (m.choose j : K)^2 * m.choose (2*j)

lemma two_cast_sub (hm : 2*m+1 = p) {k : ℕ} (hk : k ≤ m) : 2 * ((m - k : ℕ) : K) = -(2*k+1) := by
  have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast [Nat.cast_sub hk] at this ⊢; linear_combination this

lemma aS_rec (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) (n : ℕ) :
    16 * ((n:K)+1)^2 * aS K m (n+1) = (4*n+1) * (4*n+3) * aS K m n := by
  have h4 : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ (by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2)
  have hc := congrArg (fun t : ℕ => (t:K)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hc
  have e1 := Nat.choose_succ_right_eq m (2*n)
  have e2 := Nat.choose_succ_right_eq m (2*n+1)
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  unfold aS
  rcases le_or_gt (2*n+1) m with h | h
  · have c1 := congrArg (fun t : ℕ => (t:K)) e1
    have c2 := congrArg (fun t : ℕ => (t:K)) e2
    push_cast [Nat.cast_sub (by omega : 2*n ≤ m), Nat.cast_sub h] at c1 c2
    rw [show 2*(n+1) = 2*n+1+1 by ring, pow_succ]
    set i := (4:K)⁻¹
    set cb0 := (Nat.centralBinom n : K)
    set C0 := (m.choose (2*n) : K); set C1 := (m.choose (2*n+1) : K); set C2 := (m.choose (2*n+1+1) : K)
    linear_combination (16 * i * i^n * ((n:K)+1) * C2) * hc + (16 * i * i^n * (2*(n:K)+1) * cb0) * c2
      + (16 * i * i^n * cb0 * ((m:K) - (2*n+1))) * c1
      + (4 * i^n * cb0 * C0 * ((m:K) - (2*n+1)) * ((m:K) - 2*n)) * h4
      + (i^n * cb0 * C0 * (2*(m:K) + 1 - 8*n - 4)) * hcast
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(n+1))]
    rcases lt_or_eq_of_le (show m ≤ 2*n by omega) with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · subst h'
      push_cast at hcast
      have : (4*(n:K)+1) = 0 := by linear_combination hcast
      rw [this]; simp

lemma wS_rec (hm : 2*m+1 = p) (n : ℕ) :
    32 * ((n:K)+1)^3 * wS K m (n+1) = (2*n+1) * (4*n+1) * (4*n+3) * wS K m n := by
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  have e0 := Nat.choose_succ_right_eq m n
  have e1 := Nat.choose_succ_right_eq m (2*n)
  have e2 := Nat.choose_succ_right_eq m (2*n+1)
  unfold wS
  rcases le_or_gt (2*n+1) m with h | h
  · have d1 := congrArg (fun t : ℕ => (t:K)) e0
    have c1 := congrArg (fun t : ℕ => (t:K)) e1
    have c2 := congrArg (fun t : ℕ => (t:K)) e2
    push_cast [Nat.cast_sub (by omega : n ≤ m), Nat.cast_sub (by omega : 2*n ≤ m), Nat.cast_sub h] at d1 c1 c2
    have ha : (2*(n:K)+1) ≠ 0 := by
      have : ((2*n+1 : ℕ) : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      push_cast at this; exact this
    apply mul_left_cancel₀ ha
    rw [show 2*(n+1) = 2*n+1+1 by ring]
    set Cn := (m.choose n : K); set Cn1 := (m.choose (n+1) : K)
    set C0 := (m.choose (2*n) : K); set C1 := (m.choose (2*n+1) : K); set C2 := (m.choose (2*n+1+1) : K)
    set M := 2*(m:K)+1; set a := 2*(n:K)+1; set b := 4*(n:K)+1; set c := 4*(n:K)+3
    linear_combination
      (16 * (((n:K)+1) * Cn1 + Cn * ((m:K) - n)) * ((2*(n:K)+2) * (2*n+1) * C2)) * d1
      + (16 * Cn^2 * ((m:K) - n)^2 * (2*(n:K)+1)) * c2
      + (16 * Cn^2 * ((m:K) - n)^2 * ((m:K) - (2*n+1))) * c1
      + (Cn^2 * C0 * (M^3 - (b+c+2*a)*M^2 + (b*c + 2*a*(b+c) + a^2)*M - 2*a*b*c - a^2*(b+c))) * hcast
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(n+1))]
    rcases lt_or_eq_of_le (show m ≤ 2*n by omega) with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · subst h'
      push_cast at hcast
      have : (4*(n:K)+1) = 0 := by linear_combination hcast
      rw [this]; simp

noncomputable def Apol (K : Type*) [Field K] (m : ℕ) : K[X] := ∑ j ∈ range (m+1), C (aS K m j) * X^j
noncomputable def Wpol (K : Type*) [Field K] (m : ℕ) : K[X] := ∑ j ∈ range (m+1), C (wS K m j) * X^j

omit hp [CharP K p] in
lemma Apol_coeff (n : ℕ) : (Apol K m).coeff n = aS K m n := by
  unfold Apol; rw [coeff_sum_mono]
  intro j hj; unfold aS; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
omit hp [CharP K p] in
lemma Wpol_coeff (n : ℕ) : (Wpol K m).coeff n = wS K m n := by
  unfold Wpol; rw [coeff_sum_mono]
  intro j hj; unfold wS; rw [Nat.choose_eq_zero_of_lt (by omega : m < j)]; simp

lemma A_theta (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    16 * th (th (Apol K m)) = X * (16 * th (th (Apol K m)) + 16 * th (Apol K m) + 3 * Apol K m) := by
  ext n
  rcases n with _ | n
  · simp [coeff_th]
  · rw [coeff_X_mul]
    simp only [show (16 : K[X]) = C 16 from rfl, show (3 : K[X]) = C 3 from rfl, coeff_add, coeff_C_mul,
      coeff_th, Apol_coeff]
    push_cast
    linear_combination aS_rec hm h2 n

lemma W_theta (hm : 2*m+1 = p) :
    32 * th (th (th (Wpol K m))) = X * (32 * th (th (th (Wpol K m))) + 48 * th (th (Wpol K m))
      + 22 * th (Wpol K m) + 3 * Wpol K m) := by
  ext n
  rcases n with _ | n
  · simp [coeff_th]
  · rw [coeff_X_mul]
    simp only [show (32 : K[X]) = C 32 from rfl, show (48 : K[X]) = C 48 from rfl,
      show (22 : K[X]) = C 22 from rfl, show (3 : K[X]) = C 3 from rfl, coeff_add, coeff_C_mul,
      coeff_th, Wpol_coeff]
    push_cast
    linear_combination wS_rec (K := K) hm n


lemma A_ode (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : E2op (Apol K m) = 0 := by
  have h := A_theta (K := K) hm h2
  rw [th2_eq, th] at h
  apply X_mul_cancel; rw [mul_zero]; unfold E2op; linear_combination h

lemma W_ode (hm : 2*m+1 = p) : EWop (Wpol K m) = 0 := by
  have h := W_theta (K := K) hm
  rw [th3_eq, th2_eq, th] at h
  apply X_mul_cancel; rw [mul_zero]; unfold EWop; linear_combination h

omit hp [CharP K p] in
lemma Apol_natDegree : (Apol K m).natDegree ≤ m := by
  unfold Apol; apply natDegree_sum_le_of_forall_le; intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
omit hp [CharP K p] in
lemma Wpol_natDegree : (Wpol K m).natDegree ≤ m := by
  unfold Wpol; apply natDegree_sum_le_of_forall_le; intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)

/-- Finite Clausen/Legendre square: `A(x)² = W(4x(1-x))` in characteristic `p = 2m+1`. -/
theorem legendre_sq (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    Apol K m ^ 2 = (Wpol K m).comp (4 * X - 4 * X^2) := by
  rw [← sub_eq_zero]
  apply L3_unique (p := p) h2
  · have hz : (4 * X - 4 * X^2 : K[X]).natDegree ≤ 2 := by compute_degree
    have h1 : (Apol K m ^ 2).natDegree ≤ 2*m :=
      natDegree_pow_le.trans (by have := Apol_natDegree (K := K) (m := m); nlinarith)
    have h3 : ((Wpol K m).comp (4 * X - 4 * X^2)).natDegree ≤ 2*m :=
      natDegree_comp_le.trans (by have := Wpol_natDegree (K := K) (m := m); nlinarith)
    exact (natDegree_sub_le _ _).trans_lt (by omega)
  · rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow, eval_comp]
    simp only [eval_sub, eval_mul, eval_X, eval_pow]; norm_num
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, Apol_coeff, Wpol_coeff]
    simp [aS, wS]
  · rw [L3op_sub, L3op_sq, L3op_comp, A_ode hm h2, W_ode hm]; simp

end CharP

end MO491655

end

-- Franel
section

/-!
# Franel-type binomial identities over `ℕ` (Vandermonde only)

* `choose_swap`: `C(n,x) C(n-x,y) = C(n,y) C(n-y,x)`.
* `saal`: `Σ_j C(a,j) C(b,j) C(a+b+j,j) = C(a+b,a)²` (special Saalschütz), by two Vandermondes.
* `franel_macmahon`: `Σ_l C(k,l)³ = Σ_j C(k,j) C(k-j,j) C(k+j,j) 2^(k-2j)`.
-/

open Finset

namespace MO491655

lemma choose_swap (n x y : ℕ) : n.choose x * (n-x).choose y = n.choose y * (n-y).choose x := by
  by_cases h : x + y ≤ n
  · have h1 := Nat.choose_mul (n := n) (k := x+y) (s := x) (by omega)
    have h2 := Nat.choose_mul (n := n) (k := x+y) (s := y) (by omega)
    rw [← Nat.choose_symm_add] at h2
    rw [show x + y - x = y by omega] at h1; rw [show x + y - y = x by omega] at h2
    rw [← h1, ← h2]
  · have hl : n.choose x * (n-x).choose y = 0 := by
      rcases le_or_gt x n with hx | hx
      · rw [Nat.choose_eq_zero_of_lt (n := n-x) (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hx, zero_mul]
    have hr : n.choose y * (n-y).choose x = 0 := by
      rcases le_or_gt y n with hy | hy
      · rw [Nat.choose_eq_zero_of_lt (n := n-y) (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hy, zero_mul]
    rw [hl, hr]

/-- Vandermonde in range form: `C(m+n,k) = Σ_{i≤k} C(m,i) C(n,k-i)`. -/
lemma vand (m n k : ℕ) : (m+n).choose k = ∑ i ∈ range (k+1), m.choose i * n.choose (k-i) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- `C(n+j,j) = Σ_i C(n,i) C(j,i)`. -/
lemma choose_add_self (n j : ℕ) : (n+j).choose j = ∑ i ∈ range (j+1), n.choose i * j.choose i := by
  rw [vand]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [Nat.choose_symm (by omega)]

/-- `Σ_i C(a,i) C(b,i) = C(a+b,a)`. -/
lemma vand_sq (a b : ℕ) : ∑ i ∈ range (a+1), a.choose i * b.choose i = (a+b).choose a := by
  rw [vand, ← sum_range_reflect]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show a + 1 - 1 - i = a - i by omega, Nat.choose_symm (by omega : i ≤ a)]

/-- Inner Vandermonde: `Σ_j C(a,j) C(j,i) C(b,j) = C(a,i) C(a+b-i,a)` for `i ≤ a`. -/
lemma saal_inner (a b i : ℕ) (hi : i ≤ a) :
    ∑ j ∈ range (a+1), a.choose j * j.choose i * b.choose j = a.choose i * (a+b-i).choose a := by
  rw [← sum_range_add_sum_Ico _ (by omega : i ≤ a+1)]
  rw [sum_eq_zero (fun j hj => by
    simp only [mem_range] at hj; rw [Nat.choose_eq_zero_of_lt hj]; ring), zero_add,
    sum_Ico_eq_sum_range]
  have h1 : ∀ k ∈ range (a+1-i), a.choose (i+k) * (i+k).choose i * b.choose (i+k)
      = a.choose i * ((a-i).choose k * b.choose (i+k)) := by
    intro k hk
    rw [Nat.choose_mul (by omega), show i + k - i = k by omega]; ring
  rw [sum_congr rfl h1, ← mul_sum]
  congr 1
  rw [show a + b - i = (a-i) + b by omega, vand]
  rw [← sum_subset (range_subset_range.2 (by omega : a - i + 1 ≤ a + 1)) (fun x hx hx' => by
    simp only [mem_range, not_lt] at hx hx'
    rw [Nat.choose_eq_zero_of_lt (by omega : a - i < x)]; ring)]
  rw [show a + 1 - i = a - i + 1 by omega, ← sum_range_reflect]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show a - i + 1 - 1 - k = a - i - k by omega, Nat.choose_symm (by omega : k ≤ a - i),
    show i + (a - i - k) = a - k by omega]

/-- **Special Saalschütz**: `Σ_j C(a,j) C(b,j) C(a+b+j,j) = C(a+b,a)²`. -/
theorem saal (a b : ℕ) :
    ∑ j ∈ range (a+1), a.choose j * b.choose j * (a+b+j).choose j = (a+b).choose a ^ 2 := by
  calc ∑ j ∈ range (a+1), a.choose j * b.choose j * (a+b+j).choose j
      = ∑ j ∈ range (a+1), ∑ i ∈ range (a+1), (a+b).choose i * (a.choose j * j.choose i * b.choose j) := by
        apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
        rw [choose_add_self, mul_sum]
        rw [← sum_subset (range_subset_range.2 (by omega : j + 1 ≤ a + 1)) (fun i hi hi' => by
          simp only [mem_range, not_lt] at hi hi'
          rw [Nat.choose_eq_zero_of_lt (by omega : j < i)]; ring)]
        apply sum_congr rfl; intros; ring
    _ = ∑ i ∈ range (a+1), (a+b).choose i * (a.choose i * (a+b-i).choose a) := by
        rw [sum_comm]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
        rw [← mul_sum, saal_inner a b i (by omega)]
    _ = ∑ i ∈ range (a+1), (a+b).choose a * (a.choose i * b.choose i) := by
        apply sum_congr rfl; intro i hi
        have := choose_swap (a+b) i a
        rw [show a + b - a = b by omega] at this
        calc (a+b).choose i * (a.choose i * (a+b-i).choose a)
            = a.choose i * ((a+b).choose i * (a+b-i).choose a) := by ring
          _ = a.choose i * ((a+b).choose a * b.choose i) := by rw [this]
          _ = _ := by ring
    _ = (a+b).choose a ^ 2 := by rw [← mul_sum, vand_sq]; ring

/-- `Σ_l C(k,l) C(l,j) C(k-l,j) = C(k,2j) C(2j,j) 2^(k-2j)`. -/
lemma franel_inner (k j : ℕ) :
    ∑ l ∈ range (k+1), k.choose l * l.choose j * (k-l).choose j
      = k.choose (2*j) * (2*j).choose j * 2^(k-2*j) := by
  by_cases hj : 2*j ≤ k
  · rw [Nat.choose_mul (by omega), show 2*j - j = j by omega]
    rw [← sum_range_add_sum_Ico _ (by omega : j ≤ k+1)]
    rw [sum_eq_zero (fun l hl => by
      simp only [mem_range] at hl; rw [Nat.choose_eq_zero_of_lt hl]; ring), zero_add, sum_Ico_eq_sum_range]
    have h1 : ∀ x ∈ range (k+1-j), k.choose (j+x) * (j+x).choose j * (k-(j+x)).choose j
        = k.choose j * (k-j).choose j * (k-2*j).choose x := by
      intro x hx
      rw [Nat.choose_mul (by omega), show j + x - j = x by omega, mul_assoc,
        show k - (j+x) = (k-j) - x by omega, choose_swap (k-j) x j, show k - j - j = k - 2*j by omega]
      ring
    rw [sum_congr rfl h1, ← mul_sum, ← Nat.sum_range_choose]
    congr 1
    rw [sum_subset (range_subset_range.2 (by omega : k - 2*j + 1 ≤ k + 1 - j)) (fun x hx hx' => by
      simp only [mem_range, not_lt] at hx hx'
      exact Nat.choose_eq_zero_of_lt (by omega))]
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < 2*j), zero_mul, zero_mul]
    apply sum_eq_zero; intro l hl; simp only [mem_range] at hl
    rcases le_or_gt j l with h | h
    · rw [Nat.choose_eq_zero_of_lt (by omega : k - l < j)]; ring
    · rw [Nat.choose_eq_zero_of_lt h]; ring

/-- **Franel/MacMahon**: `Σ_l C(k,l)³ = Σ_j C(k,2j) C(2j,j) C(k+j,j) 2^(k-2j)`. -/
theorem franel (k : ℕ) :
    ∑ l ∈ range (k+1), k.choose l ^ 3
      = ∑ j ∈ range (k+1), k.choose (2*j) * (2*j).choose j * (k+j).choose j * 2^(k-2*j) := by
  calc ∑ l ∈ range (k+1), k.choose l ^ 3
      = ∑ l ∈ range (k+1), ∑ j ∈ range (k+1), k.choose l * l.choose j * (k-l).choose j * (k+j).choose j := by
        apply sum_congr rfl; intro l hl; simp only [mem_range] at hl
        have := saal l (k-l)
        rw [show l + (k-l) = k by omega] at this
        rw [show k.choose l ^ 3 = k.choose l * k.choose l ^ 2 by ring, ← this, mul_sum]
        rw [sum_subset (range_subset_range.2 (by omega : l + 1 ≤ k + 1)) (fun j hj hj' => by
          simp only [mem_range, not_lt] at hj hj'
          rw [Nat.choose_eq_zero_of_lt (by omega : l < j)]; ring)]
        apply sum_congr rfl; intros; ring
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j hj
        rw [← sum_mul, franel_inner]; ring

lemma strehl_inner (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (k.choose j * k.choose (n-j)) = n.choose j ^ 3 := by
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ n+1)]
  rw [sum_eq_zero (fun k hk => by
    simp only [mem_range] at hk; rw [Nat.choose_eq_zero_of_lt hk]; ring), zero_add, sum_Ico_eq_sum_range]
  have h1 : ∀ t ∈ range (n+1-j), n.choose (j+t) ^ 2 * ((j+t).choose j * (j+t).choose (n-j))
      = n.choose j ^ 2 * ((n-j).choose t * j.choose (n-j-t)) := by
    intro t ht; simp only [mem_range] at ht
    have a1 : n.choose (j+t) * (j+t).choose j = n.choose j * (n-j).choose t := by
      rw [Nat.choose_mul (n := n) (k := j+t) (s := j) (by omega), show j + t - j = t by omega]
    have a2 : n.choose (j+t) * (j+t).choose (n-j) = n.choose j * j.choose (n-j-t) := by
      by_cases h : n - j ≤ j + t
      · rw [Nat.choose_mul (n := n) (k := j+t) (s := n-j) h, Nat.choose_symm hj, show n - (n-j) = j by omega,
          ← Nat.choose_symm (by omega : j + t - (n-j) ≤ j), show j - (j + t - (n-j)) = n - j - t by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega : j + t < n - j), Nat.choose_eq_zero_of_lt (by omega : j < n-j-t)]; ring
    calc n.choose (j+t) ^ 2 * ((j+t).choose j * (j+t).choose (n-j))
        = (n.choose (j+t) * (j+t).choose j) * (n.choose (j+t) * (j+t).choose (n-j)) := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [sum_congr rfl h1, ← mul_sum, show n + 1 - j = (n-j) + 1 by omega]
  have := vand (n-j) j (n-j)
  rw [show n - j + j = n by omega, Nat.choose_symm hj] at this
  rw [← this]; ring

/-- **Strehl**: `Σ_k C(n,k)² C(2k,n) = Σ_l C(n,l)³`. -/
theorem strehl (n : ℕ) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n = ∑ l ∈ range (n+1), n.choose l ^ 3 := by
  calc ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n
      = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), n.choose k ^ 2 * (k.choose j * k.choose (n-j)) := by
        apply sum_congr rfl; intro k hk; rw [two_mul, vand, mul_sum]
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
        exact strehl_inner n j (by omega)

end MO491655

end

-- Fibre
section

/-!
# The fibre identity `5 D_F = -H`

`G(h) := R(h-4, h², 0)` expanded exactly (`G_expand`), then reduced in characteristic `p = 2m+1`
via MacMahon/Strehl and a Vandermonde regrouping to `W(-1/4)`; the CM relation closes it.
-/

open Polynomial Finset

namespace MO491655

section Expand
variable {A : Type*} [CommRing A]

lemma G_term (m j : ℕ) (hj : 2*j ≤ m) (h : A) :
    ((X - C 4)^m * ((X^2 + C (h-4) * X)^(m-2*j) * (C (h^2) * X)^j)).coeff m
      = ∑ i ∈ range (m-2*j+1), ((m-2*j).choose i * (2*m-2*j-i).choose j : A) * (-4)^(2*m-3*j-i)
          * h^(2*j+i) := by
  have e1 : (X^2 + C (h-4) * X : A[X]) = X * (C h + (X + C (-4))) := by
    simp only [map_sub, map_neg, map_ofNat]; ring
  have e2 : (X - C 4 : A[X]) = X + C (-4) := by simp [sub_eq_add_neg]
  have : ∀ P : A[X], (X + C (-4))^m * ((X * P)^(m-2*j) * (C (h^2) * X)^j)
      = C ((h^2)^j) * X^(m-j) * ((X + C (-4))^m * P^(m-2*j)) := by
    intro P; rw [show m - j = (m-2*j) + j by omega, pow_add]; simp only [map_pow]; ring
  rw [e1, e2, this, add_pow (C h) (X + C (-4)), mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show m - (m-j) = j by omega, mul_sum, finsetSum_coeff, mul_sum]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show (X + C (-4) : A[X])^m * ((C h)^i * (X + C (-4))^(m-2*j-i) * ((m-2*j).choose i : A[X]))
      = C (h^i * ((m-2*j).choose i : A)) * (X + C (-4))^(2*m-2*j-i) by
    rw [show 2*m-2*j-i = m + (m-2*j-i) by omega, pow_add, map_mul, map_natCast, C_pow]; ring]
  rw [coeff_C_mul, coeff_X_add_C_pow, show 2*m-2*j-i-j = 2*m-3*j-i by omega]
  push_cast; ring

/-- **T1**: exact expansion of `G(h) = R(h-4, h², 0)` in any commutative ring. -/
theorem G_expand (m : ℕ) (h : A) :
    Rf m (h-4) (h^2) 0 = ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : A)
        * (-4)^(2*m-3*j-i) * h^(2*j+i) := by
  rw [Rf, Cm, map_zero, add_zero, mul_sum, finsetSum_coeff]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [show ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
      * (X^2 + C (h-4) * X)^(m-2*j) * (C (h^2) * X)^j))
      = C ((m.choose (2*j) : A) * Nat.centralBinom j) * ((X - C 4)^m * ((X^2 + C (h-4) * X)^(m-2*j)
        * (C (h^2) * X)^j)) by simp only [map_mul, map_natCast]; ring]
  rw [coeff_C_mul, G_term m j (by omega), mul_sum]
  apply sum_congr rfl; intros; ring

end Expand

section Sums
variable {M : Type*} [AddCommMonoid M]

lemma sum_extend (F : ℕ → M) {N N' : ℕ} (hN : N ≤ N') (h1 : ∀ n, N ≤ n → F n = 0) :
    ∑ n ∈ range N, F n = ∑ n ∈ range N', F n :=
  sum_subset (range_subset_range.2 hN) (fun n _ hn => h1 n (by simpa using hn))

lemma sum_shift (F : ℕ → M) (k N N' : ℕ) (h0 : ∀ n < k, F n = 0) (h1 : ∀ n, N ≤ n → F n = 0)
    (hN : N ≤ k + N') : ∑ n ∈ range N, F n = ∑ t ∈ range N', F (k+t) := by
  rw [sum_extend F hN h1, sum_range_add, sum_eq_zero (fun n hn => h0 n (by simpa using hn)), zero_add]

end Sums

/-- `Σ_t C(a,t) C(a,j+t) = C(2a, a-j)` for `j ≤ a`. -/
lemma vand_shift (a j : ℕ) (hj : j ≤ a) :
    ∑ t ∈ range (a+1), a.choose t * a.choose (j+t) = (2*a).choose (a-j) := by
  rw [two_mul, vand, sum_extend (N := a - j + 1) (N' := a + 1) _ (by omega) (fun i hi => by
    rw [Nat.choose_eq_zero_of_lt (by omega : a < j + i)]; ring) |>.symm]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [← Nat.choose_symm (by omega : j + i ≤ a), show a - (j+i) = a - j - i by omega]

/-- Vandermonde collapse over `ℕ`. -/
lemma collapse_nat (m j : ℕ) (hj : 2*j ≤ m) :
    ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j
      = m.choose j ^ 2 * (2*(m-j)).choose (m-j-j) := by
  rw [sum_shift _ j (m+1) (m-j+1) (fun n hn => by rw [Nat.choose_eq_zero_of_lt hn]; ring)
    (fun n hn => by rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; ring) (by omega)]
  have h1 : ∀ t ∈ range (m-j+1), m.choose (j+t) ^ 2 * (m-(j+t)).choose j * (j+t).choose j
      = m.choose j ^ 2 * ((m-j).choose t * (m-j).choose (j+t)) := by
    intro t ht
    have a1 : m.choose (j+t) * (j+t).choose j = m.choose j * (m-j).choose t := by
      rw [Nat.choose_mul (n := m) (k := j+t) (s := j) (by omega), show j + t - j = t by omega]
    have a2 := choose_swap m (j+t) j
    calc m.choose (j+t) ^ 2 * (m-(j+t)).choose j * (j+t).choose j
        = (m.choose (j+t) * (j+t).choose j) * (m.choose (j+t) * (m-(j+t)).choose j) := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [sum_congr rfl h1, ← mul_sum, vand_shift _ _ (by omega)]

lemma collapse_zero (m j : ℕ) (hj : m < 2*j) :
    ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j = 0 := by
  apply sum_eq_zero; intro k hk
  rcases lt_or_ge k j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - k < j)]; ring

/-- `k ↔ m-k` symmetry: `2 Σ k a_k = m Σ a_k`. -/
lemma collapse_weight (m j : ℕ) :
    2 * ∑ k ∈ range (m+1), k * (m.choose k ^ 2 * (m-k).choose j * k.choose j)
      = m * ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j := by
  have hr := sum_range_reflect (fun k => k * (m.choose k ^ 2 * (m-k).choose j * k.choose j)) (m+1)
  have h1 : ∀ k ∈ range (m+1), (m + 1 - 1 - k) * (m.choose (m+1-1-k) ^ 2 * (m-(m+1-1-k)).choose j
      * (m+1-1-k).choose j) = (m - k) * (m.choose k ^ 2 * (m-k).choose j * k.choose j) := by
    intro k hk; simp only [mem_range] at hk
    rw [show m + 1 - 1 - k = m - k by omega, show m - (m-k) = k by omega, Nat.choose_symm (by omega)]; ring
  rw [sum_congr rfl h1] at hr
  rw [two_mul]; nth_rewrite 1 [← hr]; rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [← add_mul, show m - k + k = m by omega]

lemma regroup_nat (m k j : ℕ) :
    m.choose (k+j) * (k+j).choose k ^ 2 * (2*k).choose (k+j)
      = m.choose k * (m-k).choose j * Nat.centralBinom k * k.choose j := by
  have a1 : m.choose (k+j) * (k+j).choose k = m.choose k * (m-k).choose j := by
    rw [Nat.choose_mul (n := m) (k := k+j) (s := k) (by omega), show k + j - k = j by omega]
  have a2 : (2*k).choose (k+j) * (k+j).choose k = Nat.centralBinom k * k.choose j := by
    rw [Nat.choose_mul (n := 2*k) (k := k+j) (s := k) (by omega), show k + j - k = j by omega,
      show 2*k - k = k by omega, Nat.centralBinom_eq_two_mul_choose]
  calc m.choose (k+j) * (k+j).choose k ^ 2 * (2*k).choose (k+j)
      = (m.choose (k+j) * (k+j).choose k) * ((2*k).choose (k+j) * (k+j).choose k) := by ring
    _ = _ := by rw [a1, a2]; ring

section CharP
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
lemma cast_ne_K {k : ℕ} (hk : k < p) (h0 : k ≠ 0) : (k : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

/-- Reflected binomial: `C(p-1-a, j) ≡ (-1)^j C(a+j, j)`. -/
lemma choose_refl (hm : 2*m+1 = p) (a j : ℕ) (h : a + j ≤ 2*m) :
    ((2*m - a).choose j : K) = (-1)^j * ((a+j).choose j : K) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    have e1 := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq (2*m-a) j)
    have e2 := congrArg (fun t : ℕ => (t:K)) (Nat.add_one_mul_choose_eq (a+j) j)
    push_cast [Nat.cast_sub (by omega : a ≤ 2*m), Nat.cast_sub (by omega : j ≤ 2*m - a)] at e1 e2 hcast
    have hj : ((j+1 : ℕ) : K) ≠ 0 := cast_ne_K (by omega) (by omega)
    push_cast at hj
    apply mul_left_cancel₀ hj
    rw [ih (by omega)] at e1
    rw [show a + (j+1) = a + j + 1 by ring]
    linear_combination e1 - (-1:K)^j * e2 + (-1:K)^j * ((a+j).choose j : K) * hcast

/-- `C(m,k) ≡ C(2k,k) (-1/4)^k`. -/
lemma choose_half (hm : 2*m+1 = p) (k : ℕ) (hk : k ≤ m) :
    (Nat.centralBinom k : K) * (-4 : K)⁻¹^k = m.choose k := by
  have h := cast_of_zmod (R := K) (u := Nat.centralBinom k) (v := m.choose k) (w := (-4)^k)
    (by push_cast; exact central_half m hm k hk)
  have h4 : (-4 : K) ≠ 0 := by
    have : ((2:ℕ) : K) ≠ 0 := cast_ne_K (p := p) (by have := (Fact.out : p.Prime).two_le; omega) (by norm_num)
    rw [show (-4:K) = -(2*2) by norm_num]; push_cast at this; exact neg_ne_zero.2 (mul_ne_zero this this)
  rw [h]; push_cast; rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h4, one_pow, one_mul]

/-- Collapse in characteristic `p`: `Σ_k C(m,k)² C(m-k,j) C(k,j) ≡ (-1)^m w_j`. -/
lemma collapse (hm : 2*m+1 = p) (j : ℕ) :
    ∑ k ∈ range (m+1), (m.choose k ^ 2 * (m-k).choose j * k.choose j : K)
      = (-1)^m * (m.choose j ^ 2 * m.choose (2*j)) := by
  have hc : ∀ N : ℕ, (∑ k ∈ range (m+1), (m.choose k ^ 2 * (m-k).choose j * k.choose j : K))
      = ((∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j : ℕ) : K) := by
    intro _; push_cast; rfl
  rw [hc 0]
  rcases le_or_gt (2*j) m with h | h
  · rw [collapse_nat m j h]; push_cast
    have := choose_refl (K := K) hm (2*j) (m-2*j) (by omega)
    rw [show 2*m - 2*j = 2*(m-j) by omega, show 2*j + (m-2*j) = m by omega,
      Nat.choose_symm (by omega : 2*j ≤ m)] at this
    rw [show m - j - j = m - 2*j by omega, this]
    have : (-1:K)^m = (-1)^(m-2*j) := by
      rw [show m = (m-2*j) + 2*j by omega, pow_add, pow_mul]; simp
    rw [this]; ring
  · rw [collapse_zero m j h, Nat.choose_eq_zero_of_lt h]; simp

/-- Franel side to `W`, weight `αn+β`: `4 Σ_n C(m,n) (-1/4)^n (αn+β) f_n = (-1)^m Σ_j (4αj+4β-α) w_j (-1/4)^j`. -/
theorem franel_to_W_gen (hm : 2*m+1 = p) (α β : K) :
    4 * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (α*n+β)
        * ∑ l ∈ range (n+1), (n.choose l : K)^3
      = (-1)^m * ∑ j ∈ range (m+1), (4*α*j+4*β-α) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j := by
  set x := (-4:K)⁻¹
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  -- Strehl
  have hS : ∀ n, ∑ l ∈ range (n+1), (n.choose l : K)^3
      = ∑ k ∈ range (n+1), (n.choose k : K)^2 * ((2*k).choose n : K) := by
    intro n; have := congrArg (fun t : ℕ => (t:K)) (strehl n); push_cast at this; exact this.symm
  simp_rw [hS, mul_sum]
  -- extend k to range (m+1), swap, shift n = k + j
  have e1 : ∀ n ∈ range (m+1), ∑ k ∈ range (n+1), 4 * ((m.choose n : K) * x^n * (α*n+β)
      * ((n.choose k : K)^2 * ((2*k).choose n : K)))
      = ∑ k ∈ range (m+1), 4 * ((m.choose n : K) * x^n * (α*n+β) * ((n.choose k : K)^2 * ((2*k).choose n : K))) := by
    intro n hn; simp only [mem_range] at hn
    exact sum_extend _ (by omega) (fun k hk => by rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]; simp)
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ k ∈ range (m+1), ∑ n ∈ range (m+1), 4 * ((m.choose n : K) * x^n * (α*n+β)
      * ((n.choose k : K)^2 * ((2*k).choose n : K)))
      = ∑ j ∈ range (m+1), x^j * (4 * ((α*k+α*j+β) * (m.choose k ^ 2 * (m-k).choose j * k.choose j : K))) := by
    intro k hk; simp only [mem_range] at hk
    rw [sum_shift _ k (m+1) (m+1) (fun n hn => by rw [Nat.choose_eq_zero_of_lt hn]; simp)
      (fun n hn => by rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; simp) (by omega)]
    apply sum_congr rfl; intro j hj
    have r := congrArg (fun t : ℕ => (t:K)) (regroup_nat m k j); push_cast at r
    have hh := choose_half (K := K) hm k (by omega)
    rw [pow_add]; push_cast
    linear_combination (4 * x^k * x^j * (α*(k:K)+α*j+β)) * r
      + (4 * x^j * (α*(k:K)+α*j+β) * ((m-k).choose j : K) * (k.choose j : K) * (m.choose k : K)) * hh
  rw [sum_congr rfl e2, sum_comm]
  apply sum_congr rfl; intro j hj
  rw [← mul_sum]
  have w := congrArg (fun t : ℕ => (t:K)) (collapse_weight m j); push_cast at w
  have c := collapse (K := K) hm j
  set a : ℕ → K := fun k => (m.choose k ^ 2 * (m-k).choose j * k.choose j : K) with ha
  have hsplit : ∑ k ∈ range (m+1), 4 * ((α*(k:K)+α*j+β) * a k)
      = 2*α * (2 * ∑ k ∈ range (m+1), (k:K) * a k) + (4*α*j+4*β) * ∑ k ∈ range (m+1), a k := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
  rw [hsplit, w, c]
  linear_combination (α * x^j * (-1:K)^m * ((m.choose j : K)^2 * m.choose (2*j))) * hcast

theorem franel_to_W (hm : 2*m+1 = p) :
    4 * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (5*n+2)
        * ∑ l ∈ range (n+1), (n.choose l : K)^3
      = (-1)^m * ∑ j ∈ range (m+1), (20*j+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j := by
  rw [franel_to_W_gen hm 5 2]; congr 2; ext j; ring

open TrivSqZeroExt in
/-- `2(5 D_F + H)` as the weighted `T1` double sum at `h = 2`. -/
theorem fibre_dsum (m : ℕ) :
    2 * (5 * DF K m + Hv K m) = ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (5*((2*j+i : ℕ) : K)+2)) := by
  have hH : Hv K m = Rf m ((2:K)-4) (2^2) 0 := by rw [Hv]; norm_num
  have hD : DF K m = (Rf m ((inl 2 + inr 1 : D1 K) - 4) ((inl 2 + inr 1)^2) 0).snd := by
    rw [DF]; congr 3
    · ext <;> simp; norm_num
    · ext <;> simp [pow_two] <;> norm_num
  rw [hH, hD, G_expand, G_expand, snd_sum, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j hj
  rw [snd_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro i hi
  set n := 2*j+i
  simp only [snd_mul, fst_mul, snd_pow, fst_pow, fst_natCast, snd_natCast, fst_add, snd_add, fst_inl,
    snd_inl, fst_inr, snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    fst_neg, snd_neg, fst_ofNat', snd_ofNat', neg_zero, zero_add, add_zero, mul_zero, zero_mul, mul_one,
    nsmul_eq_mul]
  rcases n with _ | n
  · simp; ring
  · simp only [Nat.add_one_sub_one, Nat.pred_eq_sub_one, pow_succ]; push_cast; ring

lemma neg4_ne (hm : 2*m+1 = p) : (-4 : K) ≠ 0 := by
  have : ((2:ℕ) : K) ≠ 0 := cast_ne_K (p := p) (by have := (Fact.out : p.Prime).two_le; omega) (by norm_num)
  rw [show (-4:K) = -(2*2) by norm_num]; push_cast at this; exact neg_ne_zero.2 (mul_ne_zero this this)

/-- From the `T1` double sum to the Franel sum (mod-p reflection of `C(2m-n,j)`). -/
theorem dsum_to_franel_gen (hm : 2*m+1 = p) (α β : K) :
    ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (α*((2*j+i : ℕ) : K)+β))
      = 16^m * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (α*n+β)
          * ∑ l ∈ range (n+1), (n.choose l : K)^3 := by
  set x := (-4:K)⁻¹
  have h4 := neg4_ne (K := K) hm
  have hx : ∀ j : ℕ, x^j * (-1)^j * 4^j = 1 := by
    intro j; rw [← mul_pow, ← mul_pow, show x * (-1) * 4 = (-4)⁻¹ * (-4) by ring, inv_mul_cancel₀ h4, one_pow]
  set g : ℕ → ℕ → K := fun n j => (m.choose n : K) * x^n * (α*n+β)
    * ((n.choose (2*j) * Nat.centralBinom j * (n+j).choose j : K) * 2^(n-2*j)) with hg
  -- termwise
  have step1 : ∀ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (α*((2*j+i : ℕ) : K)+β))
      = 16^m * ∑ n ∈ range (m+1), g n j := by
    intro j hj; simp only [mem_range] at hj
    rw [sum_shift (fun n => g n j) (2*j) (m+1) (m-2*j+1)
      (fun n hn => by simp only [hg]; rw [Nat.choose_eq_zero_of_lt hn]; simp)
      (fun n hn => by simp only [hg]; rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; simp) (by omega),
      mul_sum]
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    simp only [hg]
    have c1 := congrArg (fun t : ℕ => (t:K))
      (Nat.choose_mul (n := m) (k := 2*j+i) (s := 2*j) (by omega))
    rw [show 2*j+i-2*j = i by omega] at c1; push_cast at c1
    have c2 := choose_refl (K := K) hm (2*j+i) j (by omega)
    rw [show 2*m-(2*j+i) = 2*m-2*j-i by omega] at c2
    have c3 : (-4:K)^(2*m-3*j-i) = 16^m * x^(2*j+i) * x^j := by
      rw [show 2*m-3*j-i = 2*m-(2*j+i+j) by omega, pow_sub₀ _ h4 (by omega), pow_mul]
      simp only [x, inv_pow, pow_add, mul_inv]; norm_num; ring
    have c4 : (2:K)^(2*j+i) = 2^(2*j+i-2*j) * 4^j := by
      rw [show 2*j+i-2*j = i by omega, pow_add, pow_mul]; norm_num; ring
    rw [c2, c3, c4]; push_cast
    linear_combination (16^m * x^(2*j+i) * 2^(2*j+i-2*j) * (α*(2*(j:K)+i)+β) * (Nat.centralBinom j : K)
      * ((2*j+i+j).choose j : K)) * ((m.choose (2*j) : K) * ((m-2*j).choose i : K) * hx j - c1)
  rw [sum_congr rfl step1, ← mul_sum]
  congr 1
  rw [sum_extend (fun j => ∑ n ∈ range (m+1), g n j) (N' := m+1) (by omega) (fun j hj => by
    apply sum_eq_zero; intro n hn; simp only [mem_range] at hn; simp only [hg]
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]; simp), sum_comm]
  apply sum_congr rfl; intro n hn; simp only [mem_range] at hn
  have hf := congrArg (fun t : ℕ => (t:K)) (franel n); push_cast at hf
  rw [hf, mul_sum]; symm
  rw [sum_extend _ (N' := m+1) (by omega) (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]; simp)]
  apply sum_congr rfl; intro j hj; simp only [hg, Nat.centralBinom_eq_two_mul_choose]

theorem dsum_to_franel (hm : 2*m+1 = p) :
    ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (5*((2*j+i : ℕ) : K)+2))
      = 16^m * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (5*n+2)
          * ∑ l ∈ range (n+1), (n.choose l : K)^3 := dsum_to_franel_gen hm 5 2

/-- **`H` as a Legendre value**: `H = 16^m (-1)^m W(-1/4)` in characteristic `p = 2m+1`. -/
theorem H_eq_W (hm : 2*m+1 = p) :
    Hv K m = 16^m * ((-1)^m * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j) := by
  have h4 : (4:K) ≠ 0 := by
    have := neg4_ne (K := K) hm; intro h; apply this; rw [h, neg_zero]
  have hF := franel_to_W_gen (K := K) hm 0 1
  have hD := dsum_to_franel_gen (K := K) hm 0 1
  have hH : Hv K m = Rf m ((2:K)-4) (2^2) 0 := by rw [Hv]; norm_num
  rw [hH, G_expand]
  simp only [zero_mul, zero_add, mul_one, sub_zero] at hF hD
  rw [hD]
  simp only [mul_assoc] at hF ⊢
  apply mul_left_cancel₀ h4
  rw [mul_left_comm, hF]
  simp only [mul_sum]; apply sum_congr rfl; intros; ring

end CharP

end MO491655

end

-- Lagrange
section

/-!
# Lagrange residue identity and the CM substitution lemma in the coordinate `t = 1/X`

For `τ = t·σ` with `σ(0)` a unit and `ψ = σ⁻¹`, `[tⁿ] Φ(τ)·τ'·ψ^(n+1) = [uⁿ]Φ` (for `n` below the
characteristic). With the map equation `F(t)τ'² = λ σ F(τ)` and Frobenius `(σ/τ')^p = 1 + O(t^p)` this gives
`[t^(m+e)] F^m ψ^e = λ^m [t^(m+e)] F^m` (`e` arbitrary with `m+e < p`): the doc's Laurent-residue
substitution lemma, with no Laurent series.
-/

open PowerSeries

namespace MO491655

variable {K : Type*} [Field K]


lemma D_X_mul (σ : K⟦X⟧) : (PowerSeries.derivative K) (X * σ) = σ + X * (PowerSeries.derivative K) σ := by
  rw [Derivation.leibniz]; simp; ring

lemma D_inv (σ ψ : K⟦X⟧) (h : σ * ψ = 1) : (PowerSeries.derivative K) ψ = -(ψ^2 * (PowerSeries.derivative K) σ) := by
  have h1 := congrArg (PowerSeries.derivative K) h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
  simp only [smul_eq_mul] at h1
  linear_combination ψ * h1 - (PowerSeries.derivative K) ψ * h

lemma lagrange_mono (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (n j : ℕ)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:K) ≠ 0) :
    coeff n ((X*σ)^j * (PowerSeries.derivative K) (X*σ) * ψ^(n+1)) = if j = n then 1 else 0 := by
  rw [D_X_mul]
  have hsplit : (X*σ)^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(n+1) = X^j * (σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(n+1)) := by ring
  rw [hsplit, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · subst h2
    have : σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(j+1) = (σ*ψ)^(j+1) + X * ((PowerSeries.derivative K) σ * ψ * (σ*ψ)^j) := by ring
    rw [Nat.sub_self, this, h]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by omega⟩
    have hk : 1 ≤ k := by omega
    rw [show j + k - j = k by omega]
    have hY : σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(j+k+1)
        = (σ*ψ)^(j+1) * ψ^k + X * ((PowerSeries.derivative K) σ * ψ^(k+1)) * (σ*ψ)^j := by ring
    rw [hY, h, one_pow, one_pow, one_mul, mul_one, map_add]
    have hDk : (PowerSeries.derivative K) (ψ^k) = -((k:K⟦X⟧) * ((PowerSeries.derivative K) σ * ψ^(k+1))) := by
      rw [Derivation.leibniz_pow, D_inv σ ψ h]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]; push_cast; ring
    have hc : (k:K) * coeff k (X * ((PowerSeries.derivative K) σ * ψ^(k+1))) = - ((k:K) * coeff k (ψ^k)) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
      rw [coeff_succ_X_mul]
      have := congrArg (coeff k') hDk
      rw [coeff_derivative, map_neg, ← map_natCast (C (R := K)), coeff_C_mul] at this
      push_cast at this ⊢
      linear_combination this
    have hk0 : (k:K) ≠ 0 := hn k hk (by omega)
    apply mul_left_cancel₀ hk0
    rw [mul_add, hc]; simp
  · omega
  · rfl

lemma lagrange_poly (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (n : ℕ)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:K) ≠ 0) (Φ : Polynomial K) :
    coeff n (Polynomial.aeval (X*σ) Φ * (PowerSeries.derivative K) (X*σ) * ψ^(n+1)) = Φ.coeff n := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, LinearMap.map_smul, lagrange_mono σ ψ h n _ hn, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · simp only [Finset.mem_range, not_lt] at h1
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma coeff_mul_one_add_X_pow (A B : K⟦X⟧) {n p : ℕ} (hn : n < p) :
    coeff n (A * (1 + X^p * B)) = coeff n A := by
  rw [mul_add, mul_one, map_add, show A * (X^p * B) = X^p * (A * B) by ring, coeff_X_pow_mul']
  simp [show ¬ p ≤ n by omega]

/-- **Substitution lemma** (t-coordinate form). -/
theorem cm_subst {p m : ℕ} [hp : Fact p.Prime] [CharP K p] (hm : 2*m+1 = p)
    (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (F : Polynomial K) (l : K)
    (hmap : (F : K⟦X⟧) * (PowerSeries.derivative K) (X*σ)^2 = C l * σ * Polynomial.aeval (X*σ) F)
    (e : ℕ) (he : m + e < p) :
    coeff (m+e) ((F : K⟦X⟧)^m * ψ^e) = l^m * (F^m).coeff (m+e) := by
  set τ' := (PowerSeries.derivative K) (X*σ) with hτ'
  have hσ0 : constantCoeff σ * constantCoeff ψ = 1 := by rw [← map_mul, h, map_one]
  have hτ0 : constantCoeff τ' = constantCoeff σ := by
    rw [hτ', D_X_mul]; simp
  have hτne : constantCoeff τ' ≠ 0 := by
    rw [hτ0]; intro h0; rw [h0, zero_mul] at hσ0; exact zero_ne_one hσ0
  set ω := τ'⁻¹ with hω
  have hτω : τ' * ω = 1 := PowerSeries.mul_inv_cancel τ' hτne
  -- `σω = 1 + Xχ`
  have hc1 : constantCoeff (σ * ω - 1) = 0 := by
    have h2 : constantCoeff τ' * constantCoeff ω = 1 := by rw [← map_mul, hτω, map_one]
    rw [map_sub, map_mul, map_one, ← hτ0, h2, sub_self]
  obtain ⟨χ, hχ⟩ := (PowerSeries.X_dvd_iff).2 hc1
  have : CharP K⟦X⟧ p := charP_of_injective_algebraMap (PowerSeries.C_injective) p
  have hE : (σ * ω)^p = 1 + X^p * χ^p := by
    rw [show σ * ω = 1 + X * χ by linear_combination hχ, add_pow_char, one_pow, mul_pow]
  -- the map equation to the m-th power
  have hmap' : (F : K⟦X⟧)^m * τ'^(2*m) = C (l^m) * σ^m * (Polynomial.aeval (X*σ) F)^m := by
    rw [pow_mul, ← mul_pow, hmap, map_pow]; ring
  have key : (F : K⟦X⟧)^m * ψ^e
      = C (l^m) * (Polynomial.aeval (X*σ) (F^m) * τ' * ψ^(m+e+1)) * (σ * ω)^p := by
    rw [← hm]
    calc (F : K⟦X⟧)^m * ψ^e = (F : K⟦X⟧)^m * (τ' * ω)^(2*m+1) * (σ*ψ)^(m+1) * ψ^e := by
          rw [hτω, h]; ring
      _ = ((F : K⟦X⟧)^m * τ'^(2*m)) * τ' * ω^(2*m+1) * (σ*ψ)^(m+1) * ψ^e := by ring
      _ = _ := by rw [hmap']; simp only [map_pow]; ring
  have hn : ∀ k : ℕ, 1 ≤ k → k ≤ m + e → (k:K) ≠ 0 := by
    intro k hk1 hk2 h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  rw [key, hE, coeff_mul_one_add_X_pow _ _ he, coeff_C_mul, lagrange_poly σ ψ h _ hn]

end MO491655

end

-- CMcert
section

/-!
# CM certificates for `f = X³ - (150+45s)X + (900+280s)`, `s² = 5`

The doc's cubic `X³ + aX + b` rescaled by `X ↦ X/(2s)` so that all certificates lie in `ℤ[s]`.
Polynomials here are in `t = 1/X` (`Ft = t³ f(1/t)`), except `fv` (in `X`, with parameter `v = 2u`).
Certificates generated by `unified/scripts/cm_t.py` (exact arithmetic, multipliers for `s² = 5`).
-/

open Polynomial

namespace MO491655

variable {K : Type*} [Field K] (s : K)

/-- Reversed cubic `t³ f(1/t)`. -/
noncomputable def Ft : K[X] := 1 - C (150 + 45*s) * X^2 + C (900 + 280*s) * X^3
noncomputable def kt : K[X] := 1 - C (15 + 5*s) * X + C (65 + 42*s) * X^2
noncomputable def nt : K[X] := 1 - C (30 + 10*s) * X + C (1200 + 450*s) * X^2
  - C (20250 + 10550*s) * X^3 + C (176125 + 89700*s) * X^4 - C (540000 + 279000*s) * X^5
noncomputable def dkt : K[X] := - C (15 + 5*s) + 2 * C (65 + 42*s) * X
noncomputable def dnt : K[X] := - C (30 + 10*s) + 2 * C (1200 + 450*s) * X
  - 3 * C (20250 + 10550*s) * X^2 + 4 * C (176125 + 89700*s) * X^3 - 5 * C (540000 + 279000*s) * X^4
noncomputable def dFt : K[X] := - 2 * C (150 + 45*s) * X + 3 * C (900 + 280*s) * X^2

lemma dkt_eq : derivative (kt s) = dkt s := by
  simp only [kt, dkt, derivative_add, derivative_sub, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_ofNat]; ring
lemma dnt_eq : derivative (nt s) = dnt s := by
  simp only [nt, dnt, derivative_add, derivative_sub, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_ofNat]; ring
lemma dFt_eq : derivative (Ft s) = dFt s := by
  simp only [Ft, dFt, derivative_add, derivative_sub, derivative_one,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_ofNat]; ring

variable {s}

lemma hS (hs : s^2 = 5) : (C s : K[X])^2 = 5 := by rw [← map_pow, hs]; exact map_ofNat C 5

/-- Map equation `f r'² = -5 f(r)`, `r = -n/(5k²)`, in the coordinate `t`, denominators cleared. -/
lemma map_cert (hs : s^2 = 5) :
    Ft s * (kt s^2 * nt s + X * (2 * kt s * dkt s * nt s - kt s^2 * dnt s))^2
      = kt s^2 * (nt s^3 - 25 * C (150 + 45*s) * X^2 * kt s^4 * nt s
          - 125 * C (900 + 280*s) * X^3 * kt s^6) := by
  simp only [Ft, kt, nt, dkt, dnt, map_add, map_mul, map_ofNat]
  set S : K[X] := C s
  linear_combination (338892819874560000*X^19*S^7 + 3562244376062400000*X^19*S^6 + 13304634801192000000*X^19*S^5 + 6359914129590000000*X^19*S^4 - 91951407566550000000*X^19*S^3 - 270129969969187500000*X^19*S^2 - 305570063747812500000*X^19*S - 126854267916796875000*X^19 - 322755066547200000*X^18*S^7 - 3717672190999200000*X^18*S^6 - 15523094186019000000*X^18*S^5 - 12004538260050000000*X^18*S^4 + 102070629596587500000*X^18*S^3 + 335861948091656250000*X^18*S^2 + 406990632138632812500*X^18*S + 179051799483984375000*X^18 + 134481277728000000*X^17*S^7 + 1725398994039840000*X^17*S^6 + 8131529518320600000*X^17*S^5 + 8866296901656000000*X^17*S^4 - 50752875307162500000*X^17*S^3 - 190506798647681250000*X^17*S^2 - 248788299728695312500*X^17*S - 116435943964687500000*X^17 - 32019351840000000*X^16*S^7 - 467452436761800000*X^16*S^6 - 2518147324439730000*X^16*S^5 - 3628610885636100000*X^16*S^4 + 14882433135743250000*X^16*S^3 + 65288647420183437500*X^16*S^2 + 92528312350770703125*X^16*S + 46255875477550781250*X^16 + 4764784500000000*X^15*S^7 + 81422864885880000*X^15*S^6 + 509913660045420000*X^15*S^5 + 937621868527275000*X^15*S^4 - 2858785550309500000*X^15*S^3 - 15101230431400781250*X^15*S^2 - 23396317523264843750*X^15*S - 12543808471570312500*X^15 - 453789000000000*X^14*S^7 - 9434956365450000*X^14*S^6 - 70289340686500500*X^14*S^5 - 161518805262805000*X^14*S^4 + 381918282748968750*X^14*S^3 + 2499178401583406250*X^14*S^2 + 4258734599967656250*X^14*S + 2456980064989453125*X^14 + 27011250000000*X^13*S^7 + 722872188750000*X^13*S^6 + 6617619468765500*X^13*S^5 + 18698444393779500*X^13*S^4 - 38127944309542500*X^13*S^3 - 307825343621193750*X^13*S^2 - 577465784709937500*X^13*S - 358886399927343750*X^13 - 918750000000*X^12*S^7 - 34703017187500*X^12*S^6 - 410163985318875*X^12*S^5 - 1385786046286250*X^12*S^4 + 3309205438151250*X^12*S^3 + 29366574049853125*X^12*S^2 + 59870302096218750*X^12*S + 39898426419296875*X^12 + 13671875000*X^11*S^7 + 888152343750*X^11*S^6 + 14822883671250*X^11*S^5 + 52691796366000*X^11*S^4 - 302056081501000*X^11*S^3 - 2298753302471250*X^11*S^2 - 4899242941525000*X^11*S - 3443620188281250*X^11 - 5105468750*X^10*S^6 - 172689900000*X^10*S^5 + 602322777100*X^10*S^4 + 27811866755400*X^10*S^3 + 159006423820250*X^10*S^2 + 333830399992500*X^10*S + 239391107309375*X^10 - 175781250*X^9*S^6 - 7059093750*X^9*S^5 - 175339714500*X^9*S^4 - 2066450994600*X^9*S^3 - 10070676224250*X^9*S^2 - 20410505718750*X^9*S - 14490998850000*X^9 + 217265625*X^8*S^5 + 8127326250*X^8*S^4 + 105294360450*X^8*S^3 + 548868068550*X^8*S^2 + 1163271979500*X^8*S + 847062851250*X^8 - 142537500*X^7*S^4 - 3248496500*X^7*S^3 - 22670189190*X^7*S^2 - 57977282350*X^7*S - 48496581000*X^7 + 250000*X^6*S^4 + 48806250*X^6*S^3 + 611597950*X^6*S^2 + 2216240850*X^6*S + 2406061375*X^6 - 150000*X^5*S^3 - 8618250*X^5*S^2 - 56022940*X^5*S - 88982550*X^5 + 33125*X^4*S^2 + 759375*X^4*S + 2141025*X^4 - 3250*X^3*S - 27810*X^3 + 125*X^2) * hS hs

/-- `r + X - c = f g' + f'g/2` (scaled by 5), `c = 6+2s`, `g = (8X-20s-60)/(5k)`, in `t`, cleared. -/
lemma g_cert (hs : s^2 = 5) :
    -2 * nt s + 10 * kt s^2 * (1 - C (6 + 2*s) * X)
      = Ft s * (8 - C (20*s + 60) * X) * kt s - X * dFt s * (8 - C (20*s + 60) * X) * kt s
        - 2 * X * Ft s * (- C (20*s + 60) * kt s - (8 - C (20*s + 60) * X) * dkt s) := by
  simp only [Ft, kt, nt, dkt, dFt, map_add, map_mul, map_ofNat]
  set S : K[X] := C s
  linear_combination (-17080*X^5*S - 185100*X^5 + 3900*X^4*S + 62000*X^4 - 500*X^3*S - 6960*X^3 + 350*X^2) * hS hs

/-- `-∂_v f = 2f(A + H') - H f'` (scaled by 60), with `f = fv s` in the variable `X`. -/
lemma v_cert (hs : s^2 = 5) :
    -60 * (-45 * X + 180 * C s)
      = 2 * (X^3 - C (150 + 45*s) * X + C (900 + 280*s))
          * ((-10 - 15 * C s + 2 * C s * X) + ((-20 - 30 * C s) - 8 * C s * X))
        - (400 * C s + 600 + (-20 - 30 * C s) * X - 4 * C s * X^2) * (3 * X^2 - C (150 + 45*s)) := by
  simp only [map_add, map_mul, map_ofNat]
  set S : K[X] := C s
  linear_combination (-360*X^2 + 660*X + 7200) * hS hs

end MO491655

end

-- CMseries
section

/-!
# CM relations for `K = [X^(p-1)] f^m`, `B = [X^(p-2)] f^m` (t-coordinate)

`σ = -5 k̃²/ñ` (so `τ = tσ = 1/r`), `ψ = σ⁻¹`. The substitution lemma gives `K = (-5)^m K` and
`[t^(m+1)] F^m ψ = (-5)^m B`; the `g`-certificate gives `[t^(m+1)] F^m ψ + B = (6+2s) K`.
-/

open PowerSeries

namespace MO491655

variable {K : Type*} [Field K] {s : K}


lemma cc_nt : constantCoeff (nt s : K⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe]; simp [nt]
lemma cc_kt : constantCoeff (kt s : K⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe]; simp [kt]

/-- `ν = ñ⁻¹`, `κ = k̃⁻¹`. -/
noncomputable def νs (s : K) : K⟦X⟧ := (nt s : K⟦X⟧)⁻¹
noncomputable def κs (s : K) : K⟦X⟧ := (kt s : K⟦X⟧)⁻¹
noncomputable def σs (s : K) : K⟦X⟧ := C (-5) * (kt s : K⟦X⟧)^2 * νs s
noncomputable def ψs (s : K) : K⟦X⟧ := -C (5⁻¹) * (nt s : K⟦X⟧) * κs s^2

lemma hν (s : K) : (nt s : K⟦X⟧) * νs s = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_nt]; exact one_ne_zero)
lemma hκ (s : K) : (kt s : K⟦X⟧) * κs s = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_kt]; exact one_ne_zero)

lemma hσψ (h5 : (5:K) ≠ 0) : σs s * ψs s = 1 := by
  have h5' : (5 : K⟦X⟧) * C (5⁻¹) = 1 := by
    rw [show (5 : K⟦X⟧) = C 5 from (map_ofNat C 5).symm, ← map_mul, mul_inv_cancel₀ h5, map_one]
  simp only [σs, ψs, map_neg, show (C (5:K) : K⟦X⟧) = 5 from map_ofNat C 5]
  linear_combination (5 * C (5⁻¹) * (nt s * νs s) * (kt s * κs s + 1)) * hκ s
    + 5 * C (5⁻¹) * hν s + h5'

lemma hmap (hs : s^2 = 5) :
    (Ft s : K⟦X⟧) * (PowerSeries.derivative K) (X * σs s)^2 = C (-5) * σs s * Polynomial.aeval (X * σs s) (Ft s) := by
  have hP := congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial K →+* K⟦X⟧) (map_cert hs)
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X] at hP
  have hDν : (PowerSeries.derivative K) (νs s) = -(νs s^2 * (PowerSeries.derivative K) (nt s)) := D_inv _ _ (hν s)
  have hA : Polynomial.aeval (X * σs s) (Ft s)
      = 1 - (150 + 45 * C s) * (X * σs s)^2 + (900 + 280 * C s) * (X * σs s)^3 := by
    simp only [Ft, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      PowerSeries.algebraMap_eq, map_ofNat]
  have hD5 : (PowerSeries.derivative K) (5 : K⟦X⟧) = 0 := by rw [← map_ofNat C 5]; exact derivative_C
  rw [hA, D_X_mul]
  simp only [σs, hD5, Derivation.leibniz, Derivation.leibniz_pow, hDν, derivative_coe, dkt_eq, dnt_eq,
    derivative_C, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_neg, Nat.cast_ofNat,
    show (C (5:K) : K⟦X⟧) = 5 from map_ofNat C 5, show 2 - 1 = 1 from rfl, pow_one]
  set k := (kt s : K⟦X⟧); set n := (nt s : K⟦X⟧); set dk := (dkt s : K⟦X⟧)
  set dn := (dnt s : K⟦X⟧); set ν := νs s; set F := (Ft s : K⟦X⟧); set S := (C s : K⟦X⟧)
  have hn : n * ν = 1 := hν s
  linear_combination
    (F * ((-5 * k^2 * ν + X * (-5 * k^2 * -(ν^2 * dn) + ν * (-5 * (2 * (k * dk)))))
      - 5 * ν^2 * (k^2 * n + X * (2 * k * dk * n - k^2 * dn))) * 5 * ν * (k^2 + 2 * X * k * dk)
     + 25 * k^2 * (ν * (n^2 * ν^2 + n * ν + 1) - 25 * (150 + 45 * S) * X^2 * k^4 * ν^3)) * hn
    + 25 * ν^4 * hP

omit [Field K] in
lemma D_ofNat' {K : Type*} [Field K] (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.derivative K (no_index (OfNat.ofNat n : K⟦X⟧)) = 0 := by
  rw [← map_ofNat C n]; exact derivative_C

section CharP
variable {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- Substitution lemma applied: `K = (-5)^m K`, `[t^(m+1)] F^m ψ = (-5)^m B`. -/
theorem cm_subst_KB (hm : 2*m+1 = p) (hs : s^2 = 5) (h5 : (5:K) ≠ 0) :
    (Ft s ^ m).coeff m = (-5)^m * (Ft s ^ m).coeff m ∧
    coeff (m+1) ((Ft s : K⟦X⟧)^m * ψs s) = (-5)^m * (Ft s ^ m).coeff (m+1) := by
  have h1 := cm_subst hm (σs s) (ψs s) (hσψ h5) (Ft s) (-5) (hmap hs) 0 (show m + 0 < p by omega)
  have h2 := cm_subst hm (σs s) (ψs s) (hσψ h5) (Ft s) (-5) (hmap hs) 1 (show m + 1 < p by have := (Fact.out : p.Prime).two_le; omega)
  rw [pow_zero, mul_one, ← Polynomial.coe_pow, Polynomial.coeff_coe] at h1
  rw [pow_one] at h2
  exact ⟨by simpa using h1, h2⟩

/-- The `g`-certificate as a power-series identity. -/
lemma g_series (hm : 2*m+1 = p) (hs : s^2 = 5) (h5 : (5:K) ≠ 0) :
    2 * (Ft s : K⟦X⟧)^m * (5 * ψs s + 5 - 5 * C (6 + 2*s) * X)
      = C (6 * (m:K) + 4) * ((Ft s : K⟦X⟧)^(m+1) * (8 - C (20*s+60) * X) * κs s)
        - 2 * X * (PowerSeries.derivative K) ((Ft s : K⟦X⟧)^(m+1) * (8 - C (20*s+60) * X) * κs s) := by
  have hG := congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial K →+* K⟦X⟧) (g_cert hs)
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hG
  have hDκ : (PowerSeries.derivative K) (κs s) = -(κs s^2 * (PowerSeries.derivative K) (kt s)) := D_inv _ _ (hκ s)
  have h5' : (5 : K⟦X⟧) * C (5⁻¹) = 1 := by
    rw [show (5 : K⟦X⟧) = C 5 from (map_ofNat C 5).symm, ← map_mul, mul_inv_cancel₀ h5, map_one]
  have hcast : (2 * (C (m:K)) + 1 : K⟦X⟧) = 0 := by
    have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    push_cast at this
    rw [show (2 * C (m:K) + 1 : K⟦X⟧) = C (2 * (m:K) + 1) by simp [map_ofNat], this, map_zero]
  have hDX : (PowerSeries.derivative K) (X : K⟦X⟧) = 1 := by simp
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hDκ, derivative_coe, dkt_eq, dFt_eq,
    derivative_C, smul_eq_mul, nsmul_eq_mul, map_sub, hDX, D_ofNat', mul_zero, zero_add,
    add_zero, show m + 1 - 1 = m by omega, ψs, map_add, map_mul, map_natCast, map_ofNat]
  set k := (kt s : K⟦X⟧); set dk := (dkt s : K⟦X⟧); set n := (nt s : K⟦X⟧); set κ := κs s
  set F := (Ft s : K⟦X⟧); set dF := (dFt s : K⟦X⟧); set S := (C s : K⟦X⟧); set M := (C (m:K) : K⟦X⟧)
  have hk : k * κ = 1 := hκ s
  have hMc : ((m : K⟦X⟧)) = M := by simp [M]
  simp only [Nat.cast_add, Nat.cast_one, hMc]
  set L := (8 - (20 * S + 60) * X : K⟦X⟧)
  linear_combination (F^m * κ^2) * hG
    + (-10 * F^m * (1 - (6 + 2*S) * X) * (κ * k + 1) + F^m * κ * (F*L - X*dF*L + 2*X*F*(20*S+60))) * hk
    - 2 * F^m * n * κ^2 * h5'
    - F^m * (3 * F * L * κ - X * dF * L * κ) * hcast

/-- **CM relations.** With `K₀ = [t^m] F^m = [X^(p-1)] f^m`, `B₀ = [t^(m+1)] F^m = [X^(p-2)] f^m`:
`K₀ = (-5)^m K₀` and `(-5)^m B₀ + B₀ = (6+2s) K₀`. -/
theorem cm_relations (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h5 : (5:K) ≠ 0) :
    (Ft s ^ m).coeff m = (-5)^m * (Ft s ^ m).coeff m ∧
    (-5)^m * (Ft s ^ m).coeff (m+1) + (Ft s ^ m).coeff (m+1) = (6 + 2*s) * (Ft s ^ m).coeff m := by
  obtain ⟨h1, h2'⟩ := cm_subst_KB hm hs h5
  refine ⟨h1, ?_⟩
  have hg := congrArg (coeff (m+1)) (g_series hm hs h5)
  set F := (Ft s : K⟦X⟧); set Ψ := F^(m+1) * (8 - C (20*s+60) * X) * κs s
  have hL : 2 * F^m * (5 * ψs s + 5 - 5 * C (6 + 2*s) * X)
      = C 10 * (F^m * ψs s) + C 10 * F^m - C (10 * (6 + 2*s)) * (X * F^m) := by
    simp only [map_mul, map_ofNat]; ring
  have hR : C (6 * (m:K) + 4) * Ψ - 2 * X * (PowerSeries.derivative K) Ψ = C (6 * (m:K) + 4) * Ψ - C 2 * (X * (PowerSeries.derivative K) Ψ) := by
    simp only [map_ofNat]; ring
  rw [hL, hR] at hg
  simp only [map_add, map_sub, add_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hg
  rw [h2'] at hg
  have hcast : (2 * (m:K) + 1) = 0 := by
    have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    push_cast at this; exact this
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_coe] at hg
  push_cast at hg
  have h10 : (10 : K) ≠ 0 := by
    rw [show (10:K) = 2 * 5 by norm_num]; exact mul_ne_zero h2 h5
  apply mul_left_cancel₀ h10
  linear_combination hg + 2 * coeff (m+1) Ψ * hcast

end CharP

end MO491655

end

-- CMfinal
section

/-!
# CM conclusion in terms of `Cm`

`K̂(v) = [X^(p-1)] fv^m` with `fv = X³ - 15(3v+10)X + 20s(9v+14)` equals `Cm m (12s) (45(2-v))` by the
shift `X ↦ X + 4s` (coefficient `p-1` is shift-invariant in degree `≤ 2p-2`). At `v = s` the CM relations
and the `v`-certificate give `20 q q' = -3 s q²` for `q(v) = Cm m 1 ((2-v)/16)` at `v = s`.
-/

open Polynomial Finset

namespace MO491655

section Shift
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]

/-- `[X^(p-1)]` is invariant under `X ↦ X + c` in degree `≤ 2p-2`. -/
lemma coeff_comp_shift (P : A[X]) (hP : P.natDegree ≤ 2*p - 2) (c : A) :
    (P.comp (X + C c)).coeff (p-1) = P.coeff (p-1) := by
  have hp2 := hp.out.two_le
  rw [comp_eq_sum_left, Polynomial.sum_over_range' _ (by simp) (2*p-1) (by omega), finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_add_C_pow]
  rw [Finset.sum_eq_single (p-1)]
  · simp
  · intro i hi hne
    simp only [mem_range] at hi
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · have hdvd : p ∣ i.choose (p-1) := by
        have := hp.out.dvd_choose_add (a := p-1) (b := i-(p-1)) (by omega) (by omega) (by omega)
        rwa [show p - 1 + (i - (p-1)) = i by omega] at this
      rw [(CharP.cast_eq_zero_iff A p _).2 hdvd]; simp
  · intro h; simp only [mem_range, not_lt] at h; omega

end Shift

section Family
variable {A : Type*} [CommRing A]

/-- The CM family in the coordinate `v = 2u` (rescaled by `X ↦ X/(2s)`). -/
noncomputable def fv (s v : A) : A[X] := X^3 - C (15*(3*v+10)) * X + C (20*s*(9*v+14))

lemma fv_shift {s : A} (hs : s^2 = 5) (v : A) :
    (fv s v).comp (X + C (4*s)) = X * (C 1 * X^2 + C (12*s) * X + C (45*(2-v))) := by
  have hS : (C s : A[X])^2 = 5 := by rw [← map_pow, hs]; exact map_ofNat C 5
  simp only [fv, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one]
  linear_combination (48 * X + 64 * C s) * hS

lemma fv_natDegree (s v : A) : (fv s v).natDegree ≤ 3 := by
  unfold fv; compute_degree!

variable {p m : ℕ} [Fact p.Prime] [CharP A p]

theorem Khat_eq (hm : 2*m+1 = p) {s : A} (hs : s^2 = 5) (v : A) :
    ((fv s v)^m).coeff (2*m) = Cm m (12*s) (45*(2-v)) := by
  have hdeg : ((fv s v)^m).natDegree ≤ 2*p - 2 :=
    (natDegree_pow_le).trans (by
      have := Nat.mul_le_mul_left m (fv_natDegree s v); omega)
  rw [show 2*m = p - 1 by omega, ← coeff_comp_shift _ hdeg (4*s), pow_comp, fv_shift hs, mul_pow,
    show p - 1 = m + m by omega, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, Cm_eq_coeff]

end Family

section Field
variable {K : Type*} [Field K] {s : K}

noncomputable def fhat (s : K) : K[X] := X^3 - C (150 + 45*s) * X + C (900 + 280*s)

lemma fv_self (hs : s^2 = 5) : fv s s = fhat s := by
  unfold fv fhat
  rw [show 15*(3*s+10) = 150 + 45*s by ring, show 20*s*(9*s+14) = 900 + 280*s by linear_combination 180*hs]

lemma fhat_natDegree (s : K) : (fhat s).natDegree ≤ 3 := by unfold fhat; compute_degree!

lemma Ft_reflect (s : K) : Ft s = reflect 3 (fhat s) := by
  have h : fhat s = X^3 + C (-(150 + 45*s)) * X^1 + C (900 + 280*s) := by
    unfold fhat; rw [map_neg, pow_one]; ring
  rw [h, reflect_add, reflect_add, reflect_monomial, reflect_C_mul, reflect_monomial, reflect_C,
    revAt_le (by norm_num), revAt_le (by norm_num), Ft, map_neg]
  norm_num; ring

lemma reflect_pow3 (f : K[X]) (hf : f.natDegree ≤ 3) (k : ℕ) :
    reflect (3*k) (f^k) = (reflect 3 f)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 3*(k+1) = 3*k + 3 by ring,
      reflect_mul _ _ ((natDegree_pow_le).trans (by have := Nat.mul_le_mul_left k hf; omega)) hf, ih,
      pow_succ]

lemma Ft_pow_coeff (s : K) (m j : ℕ) (hj : j ≤ 3*m) :
    (Ft s ^ m).coeff j = (fhat s ^ m).coeff (3*m - j) := by
  rw [Ft_reflect, ← reflect_pow3 _ (fhat_natDegree s), coeff_reflect, revAt_le hj]

lemma fhat_derivative (s : K) : derivative (fhat s) = 3 * X^2 - C (150 + 45*s) := by
  unfold fhat
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C]
  simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring

variable {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- `v`-derivative certificate: `60 K̂' = (-10-15s) K̂ + 2s B̂`. -/
theorem dK_cert (hm : 2*m+1 = p) (hs : s^2 = 5) (hm1 : 1 ≤ m) :
    60 * (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m)
      = (-10 - 15*s) * (fhat s ^ m).coeff (2*m) + 2*s * (fhat s ^ m).coeff (2*m-1) := by
  have hv := v_cert hs
  set f := fhat s
  set H : K[X] := 400 * C s + 600 + (-20 - 30 * C s) * X - 4 * C s * X^2
  have hcast : (2 * (m:K) + 1) = 0 := by
    have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    push_cast at this; exact this
  have hcastC : (2 * C (m:K) + 1 : K[X]) = 0 := by
    rw [show (2 * C (m:K) + 1 : K[X]) = C (2 * (m:K) + 1) by simp [map_ofNat], hcast, map_zero]
  have hdH : derivative H = (-20 - 30 * C s) - 8 * C s * X := by
    simp only [H, derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow, derivative_ofNat, derivative_neg, neg_zero]
    simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring
  have hf : (X^3 - C (150 + 45*s) * X + C (900 + 280*s) : K[X]) = f := rfl
  rw [hf, ← fhat_derivative, ← hdH] at hv
  have hfm : f^m = f^(m-1) * f := by rw [← pow_succ, Nat.sub_add_cancel hm1]
  have key : C 60 * (C (m:K) * f^(m-1) * (-45 * X + 180 * C s))
      = C (-10 - 15*s) * f^m + C (2*s) * (f^m * X) + derivative (f^m * H)
        - (2 * C (m:K) + 1) * (f^m * ((-10 - 15 * C s + 2 * C s * X) + derivative H)) := by
    rw [derivative_mul, derivative_pow, hfm]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination (-(C (m:K)) * f^(m-1)) * hv
  rw [hcastC, zero_mul, sub_zero] at key
  have hk := congrArg (fun q => q.coeff (2*m)) key
  simp only [coeff_add, coeff_C_mul, coeff_derivative] at hk
  rw [show (2*m : ℕ) = (2*m-1) + 1 by omega, coeff_mul_X, ← show (2*m : ℕ) = (2*m-1) + 1 by omega] at hk
  have hz : ((2*m : ℕ) : K) + 1 = 0 := by push_cast; exact hcast
  rw [hz, mul_zero, add_zero] at hk
  rw [← hk]

end Field

lemma pow_add_sqzero {R : Type*} [CommRing R] (a b e : R) (he : e * e = 0) (n : ℕ) :
    (a + e * b)^(n+1) = a^(n+1) + (n+1) * e * b * a^n := by
  induction n with
  | zero => ring
  | succ n ih =>
    rw [pow_succ, ih]; push_cast
    linear_combination (n+1) * b^2 * a^n * he

section Dual
open TrivSqZeroExt
variable {K : Type*} [Field K] {s : K}


lemma fv_dual (hs : s^2 = 5) :
    fv (inl s : TrivSqZeroExt K K) (inl s + inr 1)
      = (fhat s).map (inlHom K K : K →+* TrivSqZeroExt K K) + C (inr 1) * ((-45 * X + 180 * C s : K[X]).map (inlHom K K : K →+* TrivSqZeroExt K K)) := by
  have hS : (C (inl s : TrivSqZeroExt K K))^2 = 5 := by
    rw [← map_pow, show (inl s : TrivSqZeroExt K K)^2 = 5 by rw [inl_pow, hs]; rfl]
    exact map_ofNat C 5
  have hι : ∀ a : K, (inlHom K K : K →+* TrivSqZeroExt K K) a = inl a := fun _ => rfl
  unfold fv fhat
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C, Polynomial.map_ofNat, Polynomial.map_neg, hι, map_add, map_mul, map_sub, map_ofNat]
  linear_combination 180 * hS

variable {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- The dual-number value of `K̂` at `v = s + ε` has `snd` = the explicit `v`-derivative. -/
lemma dK_dual (hs : s^2 = 5) (hm1 : 1 ≤ m) :
    (((fv (inl s : TrivSqZeroExt K K) (inl s + inr 1))^m).coeff (2*m)).snd
      = (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
  have he : (C (inr 1 : TrivSqZeroExt K K)) * C (inr 1) = 0 := by rw [← map_mul, inr_mul_inr]; simp
  rw [fv_dual hs, pow_add_sqzero _ _ _ he, Nat.add_sub_cancel, ← Polynomial.map_pow, ← Polynomial.map_pow,
    show ∀ (A B : (TrivSqZeroExt K K)[X]), ((n:(TrivSqZeroExt K K)[X]) + 1) * C (inr 1) * A * B
      = C (inr 1) * (C ((n+1 : ℕ) : TrivSqZeroExt K K) * (A * B)) by intros; simp; ring,
    ← Polynomial.map_mul, show (C ((n+1 : ℕ) : TrivSqZeroExt K K)) = (C ((n+1:ℕ):K)).map (inlHom K K : K →+* TrivSqZeroExt K K) by simp,
    ← Polynomial.map_mul, coeff_add, coeff_C_mul, coeff_map, coeff_map]
  simp; ring

end Dual

section Final
open TrivSqZeroExt
variable {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]

instance charP_tsze : CharP (TrivSqZeroExt K K) p :=
  charP_of_injective_algebraMap (R := K) (A := TrivSqZeroExt K K) (inl_injective) p

/-- `Cm m (12s) (45(2-v)) = (12s)^m Cm m 1 ((2-v)/16)` over any ring with `s² = 5`, `16 c = 1`. -/
lemma Cm_rescale {A : Type*} [CommRing A] {s c : A} (hs : s^2 = 5) (hc : 16 * c = 1) (v : A) :
    Cm m (12*s) (45*(2-v)) = (12*s)^m * Cm m 1 (c * (2-v)) := by
  rw [← Cm_smul, mul_one]; congr 1
  linear_combination (-(45:A)*(2-v)) * hc - 144 * c * (2-v) * hs

/-- **CM conclusion.** `q = Cm m 1 ((2-s)/16)`, `q'` its derivative in `v` at `v = s` (dual numbers):
`20 q q' = -3 s q²`, at every prime `p = 2m+1 > 5` with `s² = 5`. -/
theorem cm_final (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0) :
    20 * Cm m (1:K) (16⁻¹ * (2 - s))
        * (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      = -3 * s * Cm m (1:K) (16⁻¹ * (2 - s))^2 := by
  have hm1 : 1 ≤ m := by have := (Fact.out : p.Prime).two_le; omega
  have h16 : (16:K) * 16⁻¹ = 1 := mul_inv_cancel₀ (by
    rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2)
  set q := Cm m (1:K) (16⁻¹ * (2 - s))
  set dq := (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
  set Kh := (fhat s ^ m).coeff (2*m)
  set Bh := (fhat s ^ m).coeff (2*m-1)
  set dK := (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m)
  -- K̂ = (12s)^m q
  have hK : Kh = (12*s)^m * q := by
    rw [← Cm_rescale hs h16 s, ← Khat_eq hm hs s, fv_self hs]
  -- K̂' = (12s)^m q'
  have hdK : dK = (12*s)^m * dq := by
    have hs' : (inl s : TrivSqZeroExt K K)^2 = 5 := by rw [inl_pow, hs]; rfl
    have hc : (16 : TrivSqZeroExt K K) * inl 16⁻¹ = 1 := by
      rw [show (16 : TrivSqZeroExt K K) = inl 16 from rfl, ← inl_mul, h16]; rfl
    have := Khat_eq (A := TrivSqZeroExt K K) hm hs' (inl s + inr 1)
    rw [Cm_rescale hs' hc, show (12 * inl s : TrivSqZeroExt K K) = inl (12 * s) by rw [inl_mul]; rfl,
      inl_pow] at this
    rw [show dK = _ from (dK_dual hs hm1).symm, this, snd_mul]
    simp only [fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul]; rfl
  -- CM relations
  obtain ⟨hr1, hr2⟩ := cm_relations hm hs h2 h5
  rw [Ft_pow_coeff s m m (by omega), show 3*m - m = 2*m by omega] at hr1 hr2
  rw [Ft_pow_coeff s m (m+1) (by omega), show 3*m - (m+1) = 2*m-1 by omega] at hr2
  have hd := dK_cert hm hs hm1
  have key : 20 * Kh * dK = -3 * s * Kh^2 := by
    by_cases h1 : (-5:K)^m = 1
    · rw [h1] at hr2
      have h60 : 3 * (20 * dK + 3 * s * Kh) = 0 := by
        linear_combination hd + s * hr2 + 2 * Kh * hs
      have := (mul_eq_zero.1 h60).resolve_left h3
      linear_combination Kh * this
    · have hK0 : Kh = 0 := by
        have : (1 - (-5:K)^m) * Kh = 0 := by linear_combination hr1
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))
      rw [hK0]; ring
  rw [hK, hdK] at key
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; exact h5 hs.symm
  have h12 : (12:K) * s ≠ 0 := mul_ne_zero (by
    rw [show (12:K) = 2*2*3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3) hs0
  have hpow : ((12:K)*s)^m * ((12:K)*s)^m ≠ 0 := mul_ne_zero (pow_ne_zero _ h12) (pow_ne_zero _ h12)
  apply mul_left_cancel₀ hpow
  linear_combination key

end Final

end MO491655

end

-- FibreCM
section

/-!
# Closing the fibre identity: CM relation ⇒ `Σ (20j+3) w_j (-1/4)^j = 0` ⇒ `5 D_F = -H`
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

section Dual
variable {K : Type*} [Field K]

/-- Values and first derivative through dual numbers. -/
lemma aeval_dual (P : K[X]) (x e : K) :
    (aeval (inl x + inr e : TrivSqZeroExt K K) P).snd = e * (derivative P).eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, snd_add, hP, hQ, derivative_add, eval_add]; ring
  | monomial n a =>
    simp only [aeval_monomial, derivative_monomial, eval_monomial, snd_mul, snd_pow, fst_pow,
      algebraMap_eq_inl, fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero, mul_zero, nsmul_eq_mul]
    rcases n with _ | n
    · simp
    · simp; ring

variable {R : Type*} [CommRing R] [Algebra K R]

/-- `Cm m 1 B = A(4B)`. -/
lemma Cm_eq_Apol (m : ℕ) (h4 : (4:K) ≠ 0) (B : R) : Cm m (1:R) B = aeval (4*B) (Apol K m) := by
  rw [Cm, Apol, map_sum]
  rw [sum_extend _ (N' := m+1) (by omega) (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*j)]; simp)]
  apply sum_congr rfl; intro j hj
  rw [map_mul, aeval_C, map_pow, aeval_X, aS, one_pow, mul_one, mul_pow]
  have : algebraMap K R (4⁻¹) * 4 = 1 := by
    rw [show (4:R) = algebraMap K R 4 from (map_ofNat _ 4).symm, ← map_mul, inv_mul_cancel₀ h4, map_one]
  have hj' : (algebraMap K R 4⁻¹)^j * 4^j = 1 := by rw [← mul_pow, this, one_pow]
  simp only [map_mul, map_pow, map_natCast]
  linear_combination (-((m.choose (2*j) : R) * (Nat.centralBinom j : R) * B^j)) * hj'

end Dual

section CharP
variable {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma W_weighted (z : K) :
    ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * z^j
      = 20 * z * (derivative (Wpol K m)).eval z + 3 * (Wpol K m).eval z := by
  rw [Wpol, derivative_sum, eval_finsetSum, eval_finsetSum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j hj
  rw [derivative_C_mul_X_pow, eval_C_mul, eval_C_mul, eval_X_pow, eval_X_pow, wS]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_sub_one, pow_succ]; push_cast; ring

/-- **CM ⇒ W**: `Σ_j (20j+3) w_j (-1/4)^j = 0` for `p = 2m+1 > 5`, `s² = 5`. -/
theorem W_cm (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0) :
    ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j = 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; exact h5 hs.symm
  have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 4*4 by norm_num]; exact mul_ne_zero h4 h4
  set x0 : K := (2 - s) / 4
  have hcm := cm_final (K := K) (s := s) hm hs h2 h3 h5
  have hq : Cm m (1:K) (16⁻¹ * (2 - s)) = (Apol K m).eval x0 := by
    rw [Cm_eq_Apol m h4, coe_aeval_eq_eval]; congr 1; simp only [x0]; field_simp; ring
  have hdq : (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      = -4⁻¹ * (derivative (Apol K m)).eval x0 := by
    rw [Cm_eq_Apol m h4, show (4 * (inl 16⁻¹ * (2 - (inl s + inr 1))) : TrivSqZeroExt K K)
        = inl x0 + inr (-4⁻¹) by
      ext
      · simp [x0]; field_simp; ring
      · simp; field_simp; norm_num]
    rw [aeval_dual]
  rw [hq, hdq] at hcm
  have hL := legendre_sq (K := K) hm h2
  have e2 := congrArg (eval x0) hL
  have e1 := congrArg (fun P => eval x0 (derivative P)) hL
  simp only [derivative_comp, derivative_pow, eval_mul, eval_pow, eval_comp] at e1 e2
  simp only [derivative_sub, derivative_mul, derivative_X, derivative_X_pow, derivative_ofNat, eval_sub,
    eval_mul, eval_add, eval_X, eval_pow, eval_ofNat, eval_C, eval_natCast, zero_mul, zero_add] at e1 e2
  have hz : 4 * x0 - 4 * x0^2 = (-4:K)⁻¹ := by
    simp only [x0]; field_simp; linear_combination (-1:K) * hs
  rw [hz] at e1 e2
  have hx0 : 4 * eval x0 (1:K[X]) - 4 * (((2:ℕ):K) * x0 ^ (2-1)) = 2 * s := by
    have hi : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
    simp only [x0, eval_one, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one, div_eq_mul_inv]
    linear_combination (2*s - 4) * hi
  rw [hx0] at e1
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at e1
  rw [W_weighted]
  apply mul_left_cancel₀ hs0
  rw [← neg_inv] at e1 e2 ⊢
  linear_combination (10 * 4⁻¹ : K) * e1 + hcm - 3 * s * e2

end CharP

end MO491655

namespace MO491655

section Assembly
variable {p m : ℕ} [hp : Fact p.Prime]

/-- `8(5 D_F + H) = 16^m (-1)^m Σ_j (20j+3) w_j (-1/4)^j` in any field of characteristic `p`. -/
lemma fibre_eq_W {K : Type*} [Field K] [CharP K p] (hm : 2*m+1 = p) :
    8 * (5 * DF K m + Hv K m) = 16^m * ((-1)^m
      * ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j) := by
  rw [← franel_to_W (K := K) hm, show (8:K) * (5 * DF K m + Hv K m) = 4 * (2 * (5 * DF K m + Hv K m)) by ring,
    fibre_dsum, dsum_to_franel (K := K) hm]; ring

/-- **Fibre identity** `5 D_F = -H` over `ZMod p`, every odd prime `p ≠ 5`. -/
theorem fibre_identity (hm : 2*m+1 = p) (hp5 : p ≠ 5) : 5 * DF (ZMod p) m = - Hv (ZMod p) m := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by have := hp.out.two_le; omega) (by norm_num); simpa using this
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  rw [← sub_eq_zero, sub_neg_eq_add]
  apply (mul_eq_zero.1 _).resolve_left h8
  rw [fibre_eq_W hm]
  by_cases hp3 : p = 3
  · subst hp3
    have : m = 1 := by omega
    subst this; simp [sum_range_succ]; exact Or.inr rfl
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 3) (by have := hp.out.two_le; omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by have := hp.out.two_le; omega) (by norm_num); simpa using this
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hf : Function.Injective f := f.injective
  haveI : CharP K p := charP_of_injective_algebraMap hf p
  have hK : ∀ n : ℕ, (n : ZMod p) ≠ 0 → (n : K) ≠ 0 := fun n hn => by
    rw [← map_natCast f]; exact (map_ne_zero_iff f hf).2 hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by norm_num : 0 < 2)
  have hW := W_cm (K := K) (s := s) hm hs (by simpa using hK 2 (by simpa using h2))
    (by simpa using hK 3 (by simpa using h3)) (by simpa using hK 5 (by simpa using h5))
  have hmap : f (∑ j ∈ range (m+1), (20*(j:ZMod p)+3) * ((m.choose j : ZMod p)^2 * m.choose (2*j))
      * (-4:ZMod p)⁻¹^j) = 0 := by
    rw [← hW]; simp [f, map_sum, map_inv₀, map_ofNat]
  rw [(map_eq_zero_iff f hf).1 hmap]; ring

end Assembly

end MO491655

end

-- Section
section

/-!
# The section identity `100 D_S = 19 H`

`R(a, a², 0) = Σ_n c_n a^(m-n)`, `V(x) = Σ c_n x^n`; telescoping gives the third-order operator
`L V = 0`; the symmetric-square invariant `I` is constant, `I(0) = 0` via the Legendre square, and at
`x = -1/2` it forces `25 V' = 6 V` once `H ≠ 0`.
-/

open Polynomial Finset

namespace MO491655

/-- `T(n,r) = C(m,2n+2r) C(2n+2r,n+r) C(m-2n-2r,n) C(m,r)`. -/
def Ts (m n r : ℕ) : ℕ :=
  m.choose (2*n+2*r) * Nat.centralBinom (n+r) * (m-2*n-2*r).choose n * m.choose r

section Expand
variable {A : Type*} [CommRing A]

lemma S_term (m j : ℕ) (hj : 2*j ≤ m) (a : A) :
    ((X - C 4)^m * ((X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j)).coeff m
      = ∑ t ∈ range (j+1), ((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t) := by
  have e1 : (X^2 + C a * X + C 0 : A[X]) = X * (X + C a) := by simp; ring
  have e2 : (X - C 4 : A[X]) = X + C (-4) := by simp [sub_eq_add_neg]
  have : (X + C (-4))^m * ((X * (X + C a))^(m-2*j) * (C (a^2) * X)^j)
      = C ((a^2)^j) * X^(m-j) * ((X + C a)^(m-2*j) * (X + C (-4))^m) := by
    rw [show m - j = (m-2*j) + j by omega, pow_add, mul_pow (X : A[X])]; simp only [map_pow]; ring
  rw [e1, e2, this, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show m - (m-j) = j by omega, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl; intro t ht; simp only [mem_range] at ht
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow]
  by_cases htn : t ≤ m - 2*j
  · rw [show m - t = 2*j + (m-2*j-t) by omega, pow_add, ← pow_mul]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2*j < t)]; simp

/-- Exact expansion of `R(a, a², 0)`. -/
theorem S_expand (m : ℕ) (a : A) :
    Rf m a (a^2) 0 = ∑ n ∈ range (m+1), ∑ r ∈ range (m+1), (Ts m n r : A) * (-4)^(m-r) * a^(m-n) := by
  rw [Rf, Cm, mul_sum, finsetSum_coeff]
  have h1 : ∀ j ∈ range (m/2+1), ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
      * (X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j)).coeff m
      = ∑ t ∈ range (j+1), (m.choose (2*j) * Nat.centralBinom j : A)
          * (((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t)) := by
    intro j hj; simp only [mem_range] at hj
    rw [show ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
        * (X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j))
        = C ((m.choose (2*j) : A) * Nat.centralBinom j) * ((X - C 4)^m * ((X^2 + C a * X + C 0)^(m-2*j)
          * (C (a^2) * X)^j)) by simp only [map_mul, map_natCast]; ring]
    rw [coeff_C_mul, S_term m j (by omega), mul_sum]
  rw [sum_congr rfl h1, range_eq_Ico]
  simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm, ← range_eq_Ico, ← range_eq_Ico]
  have h2 : ∀ t ∈ range (m/2+1), ∑ j ∈ Ico t (m/2+1), (m.choose (2*j) * Nat.centralBinom j : A)
      * (((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t))
      = ∑ r ∈ Ico 0 (m+1), (Ts m t r : A) * (-4)^(m-r) * a^(m-t) := by
    intro t ht; simp only [mem_range] at ht
    rw [sum_Ico_eq_sum_range, ← range_eq_Ico, sum_extend _ (N' := m+1) (by omega) (fun r hr => by
      rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(t+r))]; simp)]
    apply sum_congr rfl; intro r hr
    rw [Ts, show 2*(t+r) = 2*t+2*r by ring, show m - (2*t+2*r) = m-2*t-2*r by omega,
      show t + r - t = r by omega]; push_cast; ring
  rw [sum_congr rfl h2, sum_extend _ (N' := m+1) (by omega) (fun t ht => by
    apply sum_eq_zero; intro r hr; rw [Ts, Nat.choose_eq_zero_of_lt (by omega : m < 2*t+2*r)]; simp)]
  apply sum_congr rfl; intro t ht; rw [← range_eq_Ico]

end Expand

section Ratios
open Nat

lemma Ts_zero {m n r : ℕ} (h : m < 3*n+2*r) : Ts m n r = 0 := by
  unfold Ts
  rcases lt_or_ge m (2*n+2*r) with h1 | h1
  · rw [Nat.choose_eq_zero_of_lt h1]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2*n - 2*r < n)]; ring

/-- Factorial form: `T(n,r) (n+r)!² n! (m-3n-2r)! r! (m-r)! = m!²`. -/
lemma Ts_fact (m n r : ℕ) (h : 3*n+2*r ≤ m) :
    Ts m n r * ((n+r)! ^ 2 * n ! * (m-3*n-2*r)! * r ! * (m-r)!) = m ! ^ 2 := by
  have a1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2*n+2*r ≤ m)
  have a2 := Nat.choose_mul_factorial_mul_factorial (by omega : n+r ≤ 2*(n+r))
  have a3 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m-2*n-2*r)
  have a4 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m)
  rw [show 2*(n+r) - (n+r) = n+r by omega] at a2
  rw [show m - 2*n - 2*r - n = m - 3*n - 2*r by omega] at a3
  calc Ts m n r * ((n+r)! ^ 2 * n ! * (m-3*n-2*r)! * r ! * (m-r)!)
      = (m.choose (2*n+2*r) * ((2*(n+r)).choose (n+r) * (n+r)! * (n+r)!)
          * ((m-2*n-2*r).choose n * n ! * (m-3*n-2*r)!)) * (m.choose r * r ! * (m-r)!) := by
        unfold Ts Nat.centralBinom; ring
    _ = m ! ^ 2 := by
        rw [a2, a3, a4, show 2*(n+r) = 2*n+2*r by ring, show m - 2*n - 2*r = m - (2*n+2*r) by omega,
          a1]; ring

lemma fact_pos' (n : ℕ) : 0 < n ! := Nat.factorial_pos n

/-- Ratio `T(k+2,r)/T(k,r)`. -/
lemma Ts_ratio1 (m k r : ℕ) :
    Ts m (k+2) r * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2) = Ts m k r * (m-3*k-2*r).descFactorial 6 := by
  by_cases h : 3*(k+2)+2*r ≤ m
  · have e1 := Ts_fact m (k+2) r h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 6 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 6 = m - 3*(k+2) - 2*r by omega] at hd
    have f1 : (k+2+r)! = (r+k+2)*(r+k+1)*(k+r)! := by
      rw [show k+2+r = (k+r+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring_nf
    have f2 : (k+2)! = (k+2)*(k+1)*k ! := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*(k+2)-2*r))) (fact_pos' r))
      (fact_pos' (m-r)))
    calc Ts m (k+2) r * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*(k+2)-2*r)! * r ! * (m-r)!)
        = Ts m (k+2) r * ((k+2+r)! ^ 2 * (k+2)! * (m-3*(k+2)-2*r)! * r ! * (m-r)!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd]; ring
  · rw [Ts_zero (by omega : m < 3*(k+2)+2*r), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

/-- Ratio `T(k+1,r)/T(k,r)`. -/
lemma Ts_ratio2 (m k r : ℕ) :
    Ts m (k+1) r * ((k+1)*(r+k+1)^2) = Ts m k r * (m-3*k-2*r).descFactorial 3 := by
  by_cases h : 3*(k+1)+2*r ≤ m
  · have e1 := Ts_fact m (k+1) r h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 3 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 3 = m - 3*(k+1) - 2*r by omega] at hd
    have f1 : (k+1+r)! = (r+k+1)*(k+r)! := by
      rw [show k+1+r = (k+r)+1 by ring, Nat.factorial_succ]; ring_nf
    have f2 : (k+1)! = (k+1)*k ! := Nat.factorial_succ k
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*(k+1)-2*r))) (fact_pos' r))
      (fact_pos' (m-r)))
    calc Ts m (k+1) r * ((k+1)*(r+k+1)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*(k+1)-2*r)! * r ! * (m-r)!)
        = Ts m (k+1) r * ((k+1+r)! ^ 2 * (k+1)! * (m-3*(k+1)-2*r)! * r ! * (m-r)!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd]; ring
  · rw [Ts_zero (by omega : m < 3*(k+1)+2*r), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

/-- Ratio `T(k,r+1)/T(k,r)` (without the sign/power of `-4`). -/
lemma Ts_ratio3 (m k r : ℕ) :
    Ts m k (r+1) * ((r+1)*(r+k+1)^2) = Ts m k r * ((m-3*k-2*r).descFactorial 2 * (m-r)) := by
  by_cases h : 3*k+2*(r+1) ≤ m
  · have e1 := Ts_fact m k (r+1) h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 2 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 2 = m - 3*k - 2*(r+1) by omega] at hd
    have f1 : (k+(r+1))! = (r+k+1)*(k+r)! := by
      rw [show k+(r+1) = (k+r)+1 by ring, Nat.factorial_succ]; ring_nf
    have f2 : (r+1)! = (r+1)*r ! := Nat.factorial_succ r
    have f3 : (m-r)! = (m-r)*(m-(r+1))! := by
      rw [show m - r = (m-(r+1))+1 by omega, Nat.factorial_succ]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*k-2*(r+1)))) (fact_pos' r))
      (fact_pos' (m-(r+1))))
    calc Ts m k (r+1) * ((r+1)*(r+k+1)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*k-2*(r+1))! * r ! * (m-(r+1))!)
        = Ts m k (r+1) * ((k+(r+1))! ^ 2 * k ! * (m-3*k-2*(r+1))! * (r+1)! * (m-(r+1))!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd, f3]; ring
  · rw [Ts_zero (by omega : m < 3*k+2*(r+1)), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), zero_mul, mul_zero]

end Ratios

section Tel
variable {K : Type*} [Field K]

/-- Telescoper polynomial. -/
def Ptel (k r : K) : K := 256*r^4+(1056*k+560)*r^3+(1504*k^2+1712*k+432)*r^2
  +(720*k^3+1512*k^2+996*k+202)*r+216*k^3+500*k^2+334*k+65

/-- One telescoping step (the fixed rational certificate), with `m = -1/2`. -/
lemma tel_step (h2 : (2:K) ≠ 0) (k r m T0 T1 T2 T3 : K) (hcast : 2*m+1 = 0)
    (hk2 : k+2 ≠ 0) (hk1 : k+1 ≠ 0) (hr1 : r+k+1 ≠ 0) (hr2 : r+k+2 ≠ 0) (hr : r+1 ≠ 0)
    (e1 : T2 * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-3*k-2*r-2)
      *(m-3*k-2*r-3)*(m-3*k-2*r-4)*(m-3*k-2*r-5)))
    (e2 : T1 * ((k+1)*(r+k+1)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-3*k-2*r-2)))
    (e3 : T3 * (-4*(r+1)*(r+k+1)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-r))) :
    2*(k+2)*(k+1)*(2*k+3) * T2 + (3*(k+1)+116*(k+1)^3) * T1 + 3*(2*k+1)*(6*k+1)*(6*k+5) * T0
      = (r+1) * Ptel k (r+1) / (r+k+2)^2 * T3 - r * Ptel k r / (r+k+1)^2 * T0 := by
  have hm : m = -2⁻¹ := by field_simp; linear_combination hcast
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by ring]; exact mul_ne_zero h2 h2
  rw [eq_div_of_mul_eq (by simp [*]) e1, eq_div_of_mul_eq (by simp [*]) e2,
    eq_div_of_mul_eq (by simp [*]) e3, hm, Ptel, Ptel]
  field_simp
  ring

end Tel

section Rec
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
lemma cast_desc (a j : ℕ) : ((a.descFactorial j : ℕ) : K) = ∏ i ∈ range j, ((a:K) - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases h : j ≤ a
    · rw [Nat.cast_sub h]
    · have : a.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      rw [this, Nat.cast_zero] at ih; rw [← ih]; ring

variable (K) in
noncomputable def TK (m n r : ℕ) : K := (Ts m n r : K) * (-4)^(m-r)
variable (K) in
noncomputable def cS (m n : ℕ) : K := ∑ r ∈ range (m+1), TK K m n r

/-- **Three-term recurrence** for the section coefficients (telescoping over `r`). -/
theorem rec_sec (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) (k : ℕ) :
    2*((k:K)+2)*(k+1)*(2*k+3) * cS K m (k+2) + (3*((k:K)+1)+116*((k:K)+1)^3) * cS K m (k+1)
      + 3*(2*(k:K)+1)*(6*k+1)*(6*k+5) * cS K m k = 0 := by
  have hcast : 2*(m:K)+1 = 0 := by
    have := CharP.cast_eq_zero K p; rw [← hm] at this; push_cast at this; exact this
  set F : ℕ → K := fun r => (r:K) * Ptel (k:K) r / ((r:K)+k+1)^2 * TK K m k r with hF
  have step : ∀ r ∈ range (m+1), 2*((k:K)+2)*(k+1)*(2*k+3) * TK K m (k+2) r
      + (3*((k:K)+1)+116*((k:K)+1)^3) * TK K m (k+1) r + 3*(2*(k:K)+1)*(6*k+1)*(6*k+5) * TK K m k r
      = F (r+1) - F r := by
    intro r hr; simp only [mem_range] at hr
    by_cases hk : 3*k+2*r ≤ m
    · have hne : ∀ j : ℕ, j < p → j ≠ 0 → (j:K) ≠ 0 := fun j hj h0 => cast_ne_K hj h0
      have hrm : r < m ∨ m = 0 := by omega
      have m0 : m ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      have hpow : ((-4:K))^(m-r) = (-4)^(m-(r+1)) * (-4) := by
        rw [← pow_succ, show m - (r+1) + 1 = m - r by omega]
      have r1 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio1 m k r)
      have r2 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio2 m k r)
      have r3 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio3 m k r)
      have hl : ((m - 3*k - 2*r : ℕ) : K) = m - 3*k - 2*r := by
        rw [show m - 3*k - 2*r = m - (3*k+2*r) by omega, Nat.cast_sub hk]; push_cast; ring
      have hmr : ((m - r : ℕ) : K) = m - r := Nat.cast_sub (by omega)
      simp only [Nat.cast_mul, cast_desc, prod_range_succ, prod_range_zero, Nat.cast_pow,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hl, hmr, Nat.cast_zero, sub_zero, one_mul] at r1 r2 r3
      have := tel_step h2 (k:K) (r:K) (m:K) (TK K m k r) (TK K m (k+1) r) (TK K m (k+2) r) (TK K m k (r+1))
        hcast (by have := hne (k+2) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (k+1) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+k+1) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+k+2) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+1) (by omega) (by omega); push_cast at this; exact this)
        (by simp only [TK]; linear_combination r1) (by simp only [TK]; linear_combination r2)
        (by simp only [TK]; rw [hpow] at r3 ⊢; linear_combination r3)
      rw [this, hF]; push_cast; ring
    · simp only [hF, TK]
      rw [Ts_zero (by omega : m < 3*(k+2)+2*r), Ts_zero (by omega : m < 3*(k+1)+2*r),
        Ts_zero (by omega : m < 3*k+2*r), Ts_zero (by omega : m < 3*k+2*(r+1))]; simp
  have hsum := sum_congr rfl step
  rw [sum_range_sub F] at hsum
  simp only [cS, mul_sum, ← sum_add_distrib]
  rw [hsum]
  simp only [hF, TK, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  rw [Ts, Nat.choose_eq_zero_of_lt (by omega : m < m+1)]; simp

end Rec

section ODE
variable {K : Type*} [Field K]

noncomputable def Dsec : K[X] := X + 29*X^2 + 54*X^3
/-- Twice the monic symmetric-square operator, cleared. -/
noncomputable def M2op (V : K[X]) : K[X] :=
  4 * Dsec * derivative (derivative (derivative V)) + 6 * derivative Dsec * derivative (derivative V)
  + (119 + 678*X) * derivative V + 15 * V
/-- Four times the invariant `I = D(2VV''-V'²) + D'VV' + (3/4)(10x+1)V²`. -/
noncomputable def I4 (V : K[X]) : K[X] :=
  4 * Dsec * (2 * V * derivative (derivative V) - (derivative V)^2) + 4 * derivative Dsec * V * derivative V
  + 3 * (10*X + 1) * V^2

lemma Dsec_deriv : derivative (Dsec : K[X]) = 1 + 58*X + 162*X^2 := by
  unfold Dsec; simp only [derivative_add, derivative_mul, derivative_X, derivative_X_pow, derivative_ofNat]
  simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring

lemma I4_deriv (V : K[X]) : derivative (I4 V) = 2 * V * M2op V := by
  have d2 : derivative (derivative (Dsec : K[X])) = 58 + 324*X := by
    rw [Dsec_deriv]; simp only [derivative_add, derivative_mul, derivative_X, derivative_X_pow,
      derivative_ofNat, derivative_one]; simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring
  unfold I4 M2op
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
    derivative_ofNat, derivative_one, d2, map_natCast, Nat.cast_ofNat, map_ofNat]
  rw [Dsec_deriv]; ring

lemma M2_theta (V : K[X]) : X^2 * M2op V = 4 * th (th (th V)) - 6 * th (th V) + 2 * th V
    + X * (3 * th V + 116 * th (th (th V)))
    + 3 * X^2 * (72 * th (th (th V)) + 108 * th (th V) + 46 * th V + 5 * V) := by
  rw [th3_eq, th2_eq, M2op, th, Dsec_deriv, Dsec]; ring

end ODE

section SecODE
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma cS_zero {n : ℕ} (h : m < 3*n) : cS K m n = 0 := by
  unfold cS TK; apply sum_eq_zero; intro r hr; rw [Ts_zero (by omega)]; simp

variable (K) in
noncomputable def Vsec (m : ℕ) : K[X] := ∑ n ∈ range (m+1), C (cS K m n) * X^n

omit [Fact p.Prime] [CharP K p] in
lemma Vsec_coeff (n : ℕ) : (Vsec K m).coeff n = cS K m n := by
  unfold Vsec; rw [coeff_sum_mono]; intro j hj; exact cS_zero (by omega)

omit [Fact p.Prime] [CharP K p] in
lemma Vsec_natDegree : (Vsec K m).natDegree ≤ m/3 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
  rw [Vsec_coeff]; exact cS_zero (by omega)

/-- `V` satisfies the third-order (symmetric-square) equation. -/
theorem sec_ode (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : M2op (Vsec K m) = 0 := by
  have key : X^2 * M2op (Vsec K m) = 0 := by
    rw [M2_theta]; ext n
    simp only [show (4 : K[X]) = C 4 from rfl, show (6 : K[X]) = C 6 from rfl,
      show (2 : K[X]) = C 2 from rfl, show (3 : K[X]) = C 3 from rfl, show (116 : K[X]) = C 116 from rfl,
      show (72 : K[X]) = C 72 from rfl, show (108 : K[X]) = C 108 from rfl,
      show (46 : K[X]) = C 46 from rfl, show (5 : K[X]) = C 5 from rfl, mul_assoc,
      coeff_add, coeff_sub, coeff_C_mul, coeff_th, Vsec_coeff, coeff_zero]
    rcases n with _ | _ | k
    · simp
    · simp [coeff_X_pow_mul', coeff_th, Vsec_coeff]; ring
    · rw [coeff_X_mul, coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega]
      simp only [coeff_add, coeff_C_mul, coeff_th, Vsec_coeff]
      have := rec_sec (K := K) hm h2 k
      push_cast; linear_combination this
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 X_ne_zero)

omit [Fact p.Prime] in
lemma eval_of_deriv_zero (P : K[X]) (hd : P.natDegree < p) (h : derivative P = 0) (x : K) :
    P.eval x = P.coeff 0 := by
  have : P = C (P.coeff 0) := by
    ext n; rcases n with _ | n
    · simp
    · rw [coeff_C, if_neg (by omega)]
      have hc := congrArg (fun q => q.coeff n) h
      simp only [coeff_derivative, coeff_zero] at hc
      rcases lt_or_ge (n+1) p with hn | hn
      · have : ((n:K) + 1) ≠ 0 := by
          have := cast_ne_K (K := K) hn (by omega); push_cast at this; exact this
        exact (mul_eq_zero.1 hc).resolve_right this
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [this, eval_C, coeff_C_zero]

omit [Fact p.Prime] [CharP K p] in
lemma I4_natDegree (V : K[X]) (d : ℕ) (hV : V.natDegree ≤ d) : (I4 V).natDegree ≤ 2*d+3 := by
  have h1 : (derivative V).natDegree ≤ d := (natDegree_derivative_le V).trans (by omega)
  have h2 : (derivative (derivative V)).natDegree ≤ d := (natDegree_derivative_le _).trans (by omega)
  have hD : (Dsec : K[X]).natDegree ≤ 3 := by unfold Dsec; compute_degree
  have hD' : (derivative (Dsec : K[X])).natDegree ≤ 3 := (natDegree_derivative_le _).trans (by omega)
  have hn : ∀ c : ℕ, ((c : K[X])).natDegree ≤ 0 := fun c => by simp
  have h4 : ((4:K[X])).natDegree ≤ 0 := by simpa using hn 4
  have h3 : ((3:K[X])).natDegree ≤ 0 := by simpa using hn 3
  have h2c : ((2:K[X])).natDegree ≤ 0 := by simpa using hn 2
  have hl : ((10*X + 1 : K[X])).natDegree ≤ 1 := by compute_degree
  unfold I4
  apply natDegree_add_le_of_degree_le
  apply natDegree_add_le_of_degree_le
  · refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le h4 hD) (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h2c hV) h2) (natDegree_pow_le_of_le 2 h1))).trans ?_
    rw [Nat.max_def]; split_ifs <;> omega
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le h4 hD') hV) h1).trans
      (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le h3 hl) (natDegree_pow_le_of_le 2 hV)).trans
      (by omega)

/-- The invariant is constant: `I(x) = I(0)`. -/
theorem I4_const (hm : 2*m+1 = p) (hp7 : 7 ≤ p) (h2 : (2:K) ≠ 0) (x : K) :
    (I4 (Vsec K m)).eval x = (I4 (Vsec K m)).coeff 0 := by
  apply eval_of_deriv_zero
  · exact (I4_natDegree _ _ Vsec_natDegree).trans_lt (by omega)
  · rw [I4_deriv, sec_ode hm h2, mul_zero]

end SecODE

section I0
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma cb_eq (hm : 2*m+1 = p) (r : ℕ) (hr : r ≤ m) :
    (Nat.centralBinom r : K) = (-4)^r * m.choose r := by
  have h := choose_half (K := K) hm r hr
  have h4 := neg4_ne (K := K) hm
  rw [← h, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ h4, one_pow, mul_one]

lemma c0_eq (hm : 2*m+1 = p) :
    cS K m 0 = (-4)^m * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) := by
  unfold cS TK; rw [mul_sum]; apply sum_congr rfl; intro r hr; simp only [mem_range] at hr
  simp only [Ts, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_mul, Nat.cast_one, mul_one,
    Nat.sub_zero]
  rw [cb_eq hm r (by omega)]
  rw [show (-4:K)^m = (-4)^r * (-4)^(m-r) by rw [← pow_add, show r + (m-r) = m by omega]]; ring

lemma c1_eq (hm : 2*m+1 = p) :
    cS K m 1 = (-4)^(m+1) * ∑ r ∈ range (m+1),
      (m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2) := by
  unfold cS TK; rw [mul_sum]; apply sum_congr rfl; intro r hr; simp only [mem_range] at hr
  simp only [Ts, mul_one, Nat.choose_one_right]
  rcases le_or_gt (2*r+2) m with h | h
  · rw [show 2 + 2*r = 2*r+2 by ring, show 1 + r = r+1 by ring, show m - 2 - 2*r = (m-2) - 2*r by omega]
    push_cast [Nat.cast_sub (by omega : 2*r ≤ m - 2), Nat.cast_sub (by omega : 2 ≤ m)]
    rw [cb_eq hm (r+1) (by omega)]
    rw [show (-4:K)^(m+1) = (-4)^(r+1) * (-4)^(m-r) by rw [← pow_add, show r + 1 + (m-r) = m+1 by omega]]
    ring
  · rw [show 2 + 2*r = 2*r+2 by ring, Nat.choose_eq_zero_of_lt h]; simp

/-- Telescoping evaluation `16 S₁ = 80 W'(1) + 18 W(1)`. -/
lemma S1_tel (hm : 2*m+1 = p) :
    16 * ∑ r ∈ range (m+1), (m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2)
      = 80 * ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j))
        + 18 * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) := by
  have hcast : 2*(m:K)+1 = 0 := by
    have := CharP.cast_eq_zero K p; rw [← hm] at this; push_cast at this; exact this
  set w : ℕ → K := fun j => (m.choose j : K)^2 * m.choose (2*j) with hw
  set H : ℕ → K := fun i => (96*(i:K)^2 + 96*i + 18) * w i with hH
  have step : ∀ r ∈ range (m+1), 16 * ((m.choose (2*r+2) * m.choose (r+1) * m.choose r : K)
      * ((m:K) - 2*r - 2)) = (80*((r:K)+1)+18) * w (r+1) + (H r - H (r+1)) := by
    intro r hr; simp only [mem_range] at hr
    rcases lt_or_eq_of_le (show r ≤ m by omega) with h | h
    · have hA := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq m r)
      push_cast [Nat.cast_sub h.le] at hA
      have hB := wS_rec (K := K) hm r
      simp only [wS, show 2*(r+1) = 2*r+2 by ring] at hB
      have hr1 : (2*(r:K)+1) ≠ 0 := by
        have := cast_ne_K (K := K) (p := p) (k := 2*r+1) (by omega) (by omega); push_cast at this; exact this
      apply mul_left_cancel₀ hr1
      simp only [hH, hw, show 2*(r+1) = 2*r+2 by ring]; push_cast
      linear_combination 6 * hB
        + 32 * ((m.choose (2*r+2) : K) * (m.choose (r+1) : K) * ((m:K) - 2*r - 2)) * hA
        + (16 * ((m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2))
          - 16 * ((r:K)+1) * ((m.choose (r+1) : K)^2 * m.choose (2*r+2))) * hcast
    · subst h
      have m0 : r ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      simp only [hH, hw, Nat.choose_eq_zero_of_lt (by omega : r < 2*r+2),
        Nat.choose_eq_zero_of_lt (by omega : r < r+1), Nat.choose_eq_zero_of_lt (by omega : r < 2*r),
        Nat.choose_eq_zero_of_lt (by omega : r < 2*(r+1))]; simp
  rw [mul_sum, sum_congr rfl step, sum_add_distrib, sum_range_sub']
  set f : ℕ → K := fun j => (80*(j:K)+18) * w j with hf
  have e1 := sum_range_succ' f (m+1)
  have e2 := sum_range_succ f (m+1)
  have hw0 : w (m+1) = 0 := by simp only [hw]; rw [Nat.choose_eq_zero_of_lt (by omega : m < m+1)]; simp
  have hH0 : H (m+1) = 0 := by simp only [hH]; rw [hw0, mul_zero]
  have hf1 : ∑ x ∈ range (m+1), (80*((x:K)+1)+18) * w (x+1) = ∑ x ∈ range (m+1), f (x+1) := by
    apply sum_congr rfl; intros; simp only [hf]; push_cast; ring
  rw [hf1, hH0]
  have : ∑ x ∈ range (m+1), f (x+1) = ∑ j ∈ range (m+1), f j + f (m+1) - f 0 := by
    rw [← e2, e1]; ring
  rw [this, show f (m+1) = 0 by simp only [hf]; rw [hw0, mul_zero]]
  simp only [hf, hH, hw, Nat.cast_zero, Nat.choose_zero_right, mul_zero, Nat.cast_one, one_pow, mul_one]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  have : ∀ j ∈ range (m+1), (80*(j:K)+18) * ((m.choose j : K)^2 * m.choose (2*j))
      = 80 * ((j:K) * ((m.choose j : K)^2 * m.choose (2*j))) + 18 * ((m.choose j : K)^2 * m.choose (2*j)) := by
    intros; ring
  rw [sum_congr rfl this]; ring

omit [Fact p.Prime] [CharP K p] in
lemma Wd_eval (z : K) : z * (derivative (Wpol K m)).eval z
    = ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j)) * z^j := by
  rw [Wpol, derivative_sum, eval_finsetSum, mul_sum]
  apply sum_congr rfl; intro j hj
  rw [derivative_C_mul_X_pow, eval_C_mul, eval_X_pow, wS]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_sub_one, pow_succ]; push_cast; ring

omit [Fact p.Prime] [CharP K p] in
lemma W_eval (z : K) : (Wpol K m).eval z = ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) * z^j := by
  rw [Wpol, eval_finsetSum]; apply sum_congr rfl; intros; rw [eval_C_mul, eval_X_pow, wS]

omit [Fact p.Prime] [CharP K p] in
lemma W_half_alg (a a1 a2 W1 W1' h : K) (e0 : a^2 = W1) (e1 : 2*a*a1 = 0)
    (e2 : 2*a1^2 + 2*a*a2 = -8*W1')
    (ode : 16*h*(1-h)*a2 + 16*(1-2*h)*a1 - 3*a = 0) (hh : 2*h = 1) :
    W1 * (16*W1' + 3*W1) = 0 := by
  have o : 4*a2 - 3*a = 0 := by linear_combination ode + (4*(2*h-1)*a2 + 16*a1)*hh
  linear_combination 2*W1*e2 - W1*a*o + (4*a1^2 - 3*W1)*e0 - 2*a*a1*e1

/-- Legendre square at `x = 1/2`: `W(1) (16 W'(1) + 3 W(1)) = 0`. -/
lemma W_half (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    (∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)))
      * (16 * ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j))
        + 3 * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j))) = 0 := by
  set A := Apol K m; set W := Wpol K m
  set z : K[X] := 4*X - 4*X^2
  have hL := legendre_sq (K := K) hm h2
  have hz1 : derivative z = 4 - 8*X := by
    simp only [z, derivative_sub, derivative_mul, derivative_X, derivative_X_pow, derivative_ofNat]
    simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring
  have hz2 : derivative (4 - 8*X : K[X]) = -8 := by
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_ofNat]; ring
  have P1 : derivative (A^2) = 2 * A * derivative A := by rw [sq, derivative_mul]; ring
  have P2 : derivative (2 * A * derivative A) = 2 * (derivative A)^2 + 2 * A * derivative (derivative A) := by
    simp only [derivative_mul, derivative_ofNat]; ring
  have Q1 : derivative (W.comp z) = (4 - 8*X) * (derivative W).comp z := by rw [derivative_comp, hz1]
  have Q2 : derivative ((4 - 8*X) * (derivative W).comp z)
      = -8 * (derivative W).comp z + (4 - 8*X) * ((4 - 8*X) * (derivative (derivative W)).comp z) := by
    rw [derivative_mul, hz2, derivative_comp, hz1]
  have d1 := congrArg derivative hL
  rw [P1, Q1] at d1
  have d2 := congrArg derivative d1
  rw [P2, Q2] at d2
  set h : K := 2⁻¹
  have hh : 2 * h = 1 := mul_inv_cancel₀ h2
  have hzh : z.eval h = 1 := by
    simp only [z, h, eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat]; field_simp; ring
  have h48 : (4 - 8*X : K[X]).eval h = 0 := by
    simp only [h, eval_sub, eval_mul, eval_X, eval_ofNat]; field_simp; ring
  have e0 := congrArg (eval h) hL
  have e1 := congrArg (eval h) d1
  have e2 := congrArg (eval h) d2
  simp only [eval_pow, eval_comp, eval_mul, eval_add, eval_neg, eval_ofNat, hzh, h48, zero_mul, add_zero,
    mul_zero] at e0 e1 e2
  have ode := congrArg (eval h) (A_ode (K := K) hm h2)
  simp only [E2op, eval_sub, eval_add, eval_mul, eval_X, eval_ofNat, eval_one, eval_zero] at ode
  rw [show (∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j))) = W.eval 1 by rw [W_eval]; simp,
    show (∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j)))
    = (derivative W).eval 1 by rw [← one_mul ((derivative W).eval 1), Wd_eval]; simp]
  have hz' : eval h (4*X - 4*X^2 : K[X]) = 1 := hzh
  simp only [hz'] at e0 e2
  exact W_half_alg _ _ _ _ _ _ e0 e1 e2 ode hh

lemma I0_zero (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : (I4 (Vsec K m)).coeff 0 = 0 := by
  have hv0 : (Vsec K m).eval 0 = cS K m 0 := by rw [← coeff_zero_eq_eval_zero, Vsec_coeff]
  have hv1 : (derivative (Vsec K m)).eval 0 = cS K m 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, Vsec_coeff]; simp
  rw [coeff_zero_eq_eval_zero, I4, Dsec_deriv]
  simp only [Dsec, eval_add, eval_mul, eval_sub, eval_pow, eval_ofNat, eval_X, eval_one, hv0, hv1]
  rw [c0_eq hm, c1_eq hm]
  have hS := S1_tel (K := K) hm
  have hW := W_half (K := K) hm h2
  set W := ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j))
  set D := ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j))
  set S := ∑ r ∈ range (m+1), (m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2)
  linear_combination (-((-4:K)^m)^2 * W) * hS - 5 * ((-4:K)^m)^2 * hW

end I0

section Link
open TrivSqZeroExt
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

variable (K) in
/-- Reversed section polynomial: `R(a,a²,0) = U(a)`. -/
noncomputable def Usec (m : ℕ) : K[X] := ∑ n ∈ range (m+1), C (cS K m n) * X^(m-n)

omit [Fact p.Prime] [CharP K p] in
lemma Rf_Usec {R : Type*} [CommRing R] [Algebra K R] (a : R) : Rf m a (a^2) 0 = aeval a (Usec K m) := by
  rw [S_expand, Usec, map_sum]; apply sum_congr rfl; intro n hn
  rw [map_mul, aeval_C, map_pow, aeval_X, cS, map_sum, sum_mul]; apply sum_congr rfl; intros
  simp only [TK, map_mul, map_pow, map_neg, map_natCast, map_ofNat]

omit [Fact p.Prime] [CharP K p] in
lemma Usec_eval (u x : K) (hux : u * x = 1) : (Usec K m).eval u = u^m * (Vsec K m).eval x := by
  rw [Usec, Vsec, eval_finsetSum, eval_finsetSum, mul_sum]; apply sum_congr rfl; intro n hn
  simp only [mem_range] at hn
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rw [eval_C_mul, eval_C_mul, eval_X_pow, eval_X_pow, show n + k - n = k by omega]
  have hp : u^n * x^n = 1 := by rw [← mul_pow, hux, one_pow]
  linear_combination (-(cS K (n+k) n * u^k)) * hp

omit [Fact p.Prime] [CharP K p] in
lemma Usec_deriv (u x : K) (hux : u * x = 1) : u * (derivative (Usec K m)).eval u
    = m * (Usec K m).eval u - u^m * (x * (derivative (Vsec K m)).eval x) := by
  rw [Usec, Vsec, derivative_sum, derivative_sum, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  simp only [mul_sum]; rw [← sum_sub_distrib]
  apply sum_congr rfl; intro n hn
  simp only [mem_range] at hn
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  simp only [derivative_C_mul_X_pow, eval_C_mul, eval_X_pow, show n + k - n = k by omega]
  have hp : u^n * x^n = 1 := by rw [← mul_pow, hux, one_pow]
  set c := cS K (n+k) n
  rcases n with _ | n <;> rcases k with _ | k
  · simp
  · simp only [Nat.add_one_sub_one]; push_cast; ring
  · simp only [Nat.add_one_sub_one]; push_cast
    linear_combination (c * ((n:K)+1)) * hp
  · simp only [Nat.add_one_sub_one]; push_cast
    linear_combination (c * ((n:K)+1) * u^(k+1)) * hp

omit [Fact p.Prime] [CharP K p] in
lemma I4_half (V : K[X]) (x : K) (hx : 2*x + 1 = 0) :
    (I4 V).eval x = 2 * V.eval x * (25 * (derivative V).eval x - 6 * V.eval x) := by
  rw [I4, Dsec_deriv]
  simp only [Dsec, eval_add, eval_mul, eval_sub, eval_pow, eval_ofNat, eval_X, eval_one]
  set v := V.eval x; set v1 := (derivative V).eval x; set v2 := (derivative (derivative V)).eval x
  linear_combination (4*x*(27*x+1)*(2*v*v2 - v1^2) + 2*(162*x-23)*v*v1 + 15*v^2) * hx

/-- Section values through `U`: `H = U(-2)`, `D_S = U'(-2)`. -/
lemma Hv_Usec : Hv K m = (Usec K m).eval (-2) := by
  rw [Hv, show (4:K) = (-2)^2 by norm_num, Rf_Usec (K := K), coe_aeval_eq_eval]

omit [Fact p.Prime] [CharP K p] in
lemma DS_Usec : DS K m = (derivative (Usec K m)).eval (-2) := by
  rw [DS, show (inl 4 + inr (-4) : D1 K) = (inl (-2) + inr 1)^2 by ext <;> simp <;> norm_num, Rf_Usec (K := K),
    aeval_dual, one_mul]

/-- **Section identity** in any field of characteristic `p ≥ 7`, given `H ≠ 0`. -/
theorem section_identity (hm : 2*m+1 = p) (hp7 : 7 ≤ p) (h2 : (2:K) ≠ 0) (hH : Hv K m ≠ 0) :
    100 * DS K m = 19 * Hv K m := by
  set x : K := -2⁻¹
  have hux : (-2:K) * x = 1 := by simp only [x]; field_simp
  have hx : 2*x + 1 = 0 := by simp only [x]; field_simp; ring
  have hmK : 2*(m:K) + 1 = 0 := by
    have := CharP.cast_eq_zero K p; rw [← hm] at this; push_cast at this; exact this
  have hI := I4_const (K := K) hm hp7 h2 x
  rw [I0_zero hm h2, I4_half _ x hx] at hI
  have hU := Usec_eval (K := K) (m := m) _ _ hux
  have hD := Usec_deriv (K := K) (m := m) _ _ hux
  rw [← Hv_Usec] at hU hD
  rw [← DS_Usec] at hD
  have hV : (Vsec K m).eval x ≠ 0 := by rintro h; rw [h, mul_zero] at hU; exact hH hU
  have key : 25 * (derivative (Vsec K m)).eval x - 6 * (Vsec K m).eval x = 0 := by
    rcases mul_eq_zero.1 hI with h | h
    · exact absurd h (mul_ne_zero h2 hV)
    · exact h
  -- `-2 DS = m H - (-2)^m x V'`, `H = (-2)^m V`, `x = -1/2`, `2m+1 = 0`
  have hi : (2:K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  set P := (-2:K)^m
  set v := (Vsec K m).eval x; set v1 := (derivative (Vsec K m)).eval x
  simp only [x] at hD
  linear_combination (-50:K) * hD - 25 * Hv K m * hmK - 25 * P * v1 * hi + 6 * hU - P * key

end Link

end MO491655

end

-- Neg5
section
open scoped NumberTheorySymbols

theorem neg5_pow (p m : ℕ) [Fact p.Prime] (hm : 2*m+1=p)
    (h : p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) : ((-5:ℤ):ZMod p)^m = 1 := by
  have hp : Odd p := ⟨m, by omega⟩
  have hp2 : p / 2 = m := by omega
  have key : legendreSym p (-5) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have e : (-5:ℤ) = (-1)*((5:ℕ):ℤ) := by norm_num
    rw [e, jacobiSym.mul_left, jacobiSym.at_neg_one hp,
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hp, jacobiSym.mod_left (p:ℤ) 5]
    rcases h with h|h|h|h
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 1 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 3 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 2 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 4 := by omega
      rw [this]; norm_num
  have := legendreSym.eq_pow p (-5)
  rw [key, hp2] at this
  simpa using this.symm

end

-- HNonzero
section

/-!
# `H ≠ 0` when `(-5)^m = 1`, the section identity over `ZMod p`, and H2

`H = 16^m (-1)^m W(-1/4) = 16^m (-1)^m A(x₀)²` with `x₀ = (2-s)/4`. In the classes, the CM relations give
`20 q' + 3 s q = 0`, so `A(x₀) = 0` forces `A'(x₀) = 0`; the Legendre ODE at the ordinary point `x₀`
then kills every derivative, and Taylor (degree `< p`) gives `A = 0`, against `A(0) = 1`.
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

section Uniq
variable {K : Type*} [Field K]

/-- The Legendre ODE differentiated `k` times. -/
lemma ode_iter (A : K[X]) (h : E2op A = 0) (k : ℕ) :
    16 * (X - X^2) * derivative (derivative (derivative^[k] A))
      + 16 * ((k:K[X]) + 1) * (1 - 2*X) * derivative (derivative^[k] A)
      - (16 * (k:K[X])^2 + 16 * (k:K[X]) + 3) * derivative^[k] A = 0 := by
  induction k with
  | zero => simp only [E2op] at h; simp only [Function.iterate_zero, id, Nat.cast_zero]; linear_combination h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set a := derivative^[k] A
    have d := congrArg derivative ih
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_X_pow,
      derivative_natCast, derivative_ofNat, derivative_one, derivative_zero, derivative_pow,
      Nat.cast_ofNat, map_ofNat, map_natCast, pow_one, Nat.add_one_sub_one, mul_zero, zero_mul] at d
    push_cast
    linear_combination d

lemma iter_eval_zero (A : K[X]) (h : E2op A = 0) (h2 : (2:K) ≠ 0) (x : K) (hx : x - x^2 ≠ 0)
    (h0 : A.eval x = 0) (h1 : (derivative A).eval x = 0) (k : ℕ) :
    (derivative^[k] A).eval x = 0 ∧ (derivative^[k+1] A).eval x = 0 := by
  induction k with
  | zero => exact ⟨h0, by simpa using h1⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e := congrArg (eval x) (ode_iter A h k)
    rw [← Function.iterate_succ_apply' derivative, ← Function.iterate_succ_apply' derivative] at e
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one, eval_natCast,
      ih.1, ih.2, mul_zero, sub_zero, add_zero, eval_zero] at e
    have h16 : (16:K) * (x - x^2) ≠ 0 :=
      mul_ne_zero (by rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2) hx
    exact (mul_eq_zero.1 e).resolve_left h16

lemma eq_zero_of_iter {p : ℕ} [hp : Fact p.Prime] [CharP K p] (A : K[X]) (hd : A.natDegree < p) (x : K)
    (hz : ∀ k, (derivative^[k] A).eval x = 0) : A = 0 := by
  rw [← taylor_eq_zero x]; ext k; rw [taylor_coeff, coeff_zero]
  rcases lt_or_ge k p with hk | hk
  · have e := congrFun (factorial_smul_hasseDeriv (R := K) (k := k)) A
    simp only [LinearMap.coe_smul, Pi.smul_apply] at e
    have := congrArg (eval x) e
    rw [hz, eval_smul, nsmul_eq_mul] at this
    have hf : (k.factorial : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]; intro hdv
      exact absurd ((Nat.Prime.dvd_factorial hp.out).1 hdv) (by omega)
    exact (mul_eq_zero.1 this).resolve_left hf
  · rw [← taylor_coeff]; exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)

end Uniq

section Strong
variable {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- **Strong CM relation** in the classes: `20 q' + 3 s q = 0` when `(-5)^m = 1`. -/
theorem cm_strong (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (h1 : (-5:K)^m = 1) :
    20 * (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      + 3 * s * Cm m (1:K) (16⁻¹ * (2 - s)) = 0 := by
  have hm1 : 1 ≤ m := by have := (Fact.out : p.Prime).two_le; omega
  have h16 : (16:K) * 16⁻¹ = 1 := mul_inv_cancel₀ (by
    rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2)
  set q := Cm m (1:K) (16⁻¹ * (2 - s))
  set dq := (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
  set Kh := (fhat s ^ m).coeff (2*m)
  set Bh := (fhat s ^ m).coeff (2*m-1)
  set dK := (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m)
  have hK : Kh = (12*s)^m * q := by
    rw [← Cm_rescale hs h16 s, ← Khat_eq hm hs s, fv_self hs]
  have hdK : dK = (12*s)^m * dq := by
    have hs' : (inl s : TrivSqZeroExt K K)^2 = 5 := by rw [inl_pow, hs]; rfl
    have hc : (16 : TrivSqZeroExt K K) * inl 16⁻¹ = 1 := by
      rw [show (16 : TrivSqZeroExt K K) = inl 16 from rfl, ← inl_mul, h16]; rfl
    have := Khat_eq (A := TrivSqZeroExt K K) hm hs' (inl s + inr 1)
    rw [Cm_rescale hs' hc, show (12 * inl s : TrivSqZeroExt K K) = inl (12 * s) by rw [inl_mul]; rfl,
      inl_pow] at this
    rw [show dK = _ from (dK_dual hs hm1).symm, this, snd_mul]
    simp only [fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul]; rfl
  obtain ⟨hr1, hr2⟩ := cm_relations hm hs h2 h5
  rw [Ft_pow_coeff s m m (by omega), show 3*m - m = 2*m by omega] at hr1 hr2
  rw [Ft_pow_coeff s m (m+1) (by omega), show 3*m - (m+1) = 2*m-1 by omega] at hr2
  have hd := dK_cert hm hs hm1
  rw [h1] at hr2
  have h60 : 3 * (20 * dK + 3 * s * Kh) = 0 := by
    linear_combination hd + s * hr2 + 2 * Kh * hs
  have key := (mul_eq_zero.1 h60).resolve_left h3
  rw [hK, hdK] at key
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; exact h5 hs.symm
  have h12 : (12:K) * s ≠ 0 := mul_ne_zero (by
    rw [show (12:K) = 2*2*3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3) hs0
  apply mul_left_cancel₀ (pow_ne_zero m h12)
  linear_combination key

/-- `A((2-s)/4) ≠ 0` in the classes. -/
theorem Ax0_ne (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (h1 : (-5:K)^m = 1) : (Apol K m).eval ((2 - s)/4) ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 4*4 by norm_num]; exact mul_ne_zero h4 h4
  set x0 : K := (2 - s) / 4
  have hc := cm_strong (K := K) (s := s) hm hs h2 h3 h5 h1
  have hq : Cm m (1:K) (16⁻¹ * (2 - s)) = (Apol K m).eval x0 := by
    rw [Cm_eq_Apol m h4, coe_aeval_eq_eval]; congr 1; simp only [x0]; field_simp; ring
  have hdq : (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      = -4⁻¹ * (derivative (Apol K m)).eval x0 := by
    rw [Cm_eq_Apol m h4, show (4 * (inl 16⁻¹ * (2 - (inl s + inr 1))) : TrivSqZeroExt K K)
        = inl x0 + inr (-4⁻¹) by
      ext
      · simp [x0]; field_simp; ring
      · simp; field_simp; norm_num]
    rw [aeval_dual]
  rw [hq, hdq] at hc
  intro hA
  have hz : 4 * x0 - 4 * x0^2 = (-4:K)⁻¹ := by
    simp only [x0]; field_simp; linear_combination (-1:K) * hs
  have hx : x0 - x0^2 ≠ 0 := by
    intro h
    have : (-4:K)⁻¹ = 0 := by rw [← hz]; linear_combination 4 * h
    exact inv_ne_zero (neg_ne_zero.2 h4) this
  have hA1 : (derivative (Apol K m)).eval x0 = 0 := by
    rw [hA] at hc
    have hi : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
    have : (5:K) * (derivative (Apol K m)).eval x0 = 0 := by
      linear_combination (-1:K) * hc - 5 * (derivative (Apol K m)).eval x0 * hi
    exact (mul_eq_zero.1 this).resolve_left h5
  have hode := A_ode (K := K) hm h2
  have h0 := eq_zero_of_iter (p := p) (Apol K m)
    (lt_of_le_of_lt (Apol_natDegree (K := K) (m := m)) (by omega)) x0
    (fun k => (iter_eval_zero _ hode h2 x0 hx hA hA1 k).1)
  have := congrArg (fun P => P.coeff 0) h0
  simp [Apol_coeff, aS] at this

/-- **`H ≠ 0`** in the classes (field version). -/
theorem H_ne (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (h1 : (-5:K)^m = 1) : Hv K m ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  set x0 : K := (2 - s) / 4
  have hA := Ax0_ne (K := K) (s := s) hm hs h2 h3 h5 h1
  have hz : 4 * x0 - 4 * x0^2 = (-4:K)⁻¹ := by
    simp only [x0]; field_simp; linear_combination (-1:K) * hs
  have hL := congrArg (eval x0) (legendre_sq (K := K) hm h2)
  simp only [eval_pow, eval_comp, eval_sub, eval_mul, eval_X, eval_ofNat] at hL
  rw [hz] at hL
  rw [H_eq_W hm, ← W_eval, ← hL]
  have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2
  exact mul_ne_zero (pow_ne_zero _ h16) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero 2 hA))

end Strong

section Assembly
variable {p m : ℕ} [hp : Fact p.Prime]

/-- **Section identity** `100 D_S = 19 H` over `ZMod p`, in the classes `p ≡ 1,3,7,9 (20)`. -/
theorem section_identity_modp (hm : 2*m+1 = p) (hc : p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) :
    100 * DS (ZMod p) m = 19 * Hv (ZMod p) m := by
  have hp2 := hp.out.two_le
  by_cases hp3 : p = 3
  · subst hp3
    obtain rfl : m = 1 := by omega
    rw [Hv_Usec, DS_Usec]
    simp [Usec, cS, TK, Ts, sum_range_succ]
    norm_num
    have h : ((-400:ℤ) : ZMod 3) = ((152:ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ 3).2 (by norm_num [Int.ModEq])
    push_cast at h; exact h
  have hp7 : 7 ≤ p := by
    rcases hc with h | h | h | h <;> omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by omega) (by norm_num); simpa using this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 3) (by omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by omega) (by norm_num); simpa using this
  apply section_identity hm hp7 h2
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hf : Function.Injective f := f.injective
  haveI : CharP K p := charP_of_injective_algebraMap hf p
  have hK : ∀ n : ℕ, (n : ZMod p) ≠ 0 → (n : K) ≠ 0 := fun n hn => by
    rw [← map_natCast f]; exact (map_ne_zero_iff f hf).2 hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by norm_num : 0 < 2)
  have h1 : (-5:K)^m = 1 := by
    have := congrArg f (neg5_pow p m hm hc)
    simpa [f, map_pow, map_neg, map_ofNat] using this
  have hHK := H_ne (K := K) (s := s) hm hs (by simpa using hK 2 (by simpa using h2))
    (by simpa using hK 3 (by simpa using h3)) (by simpa using hK 5 (by simpa using h5)) h1
  intro h0; apply hHK
  have := Rf_map f m (-2) 4 0
  rw [Hv] at h0; rw [h0, map_zero] at this
  rw [Hv]; simpa [f, map_neg, map_ofNat] using this.symm

end Assembly

/-- **H2.** -/
theorem H2 : OMA.R_mo_491655_R1.H2 := by
  apply H2_of_dirs
  intro p m _ hm hc
  exact ⟨fibre_identity hm (by omega), section_identity_modp hm hc⟩

end MO491655

end


-- Telescoping certificate from proofs/mo-491655.R1.H2.R1.H1.lean.
namespace SunTelescoping

/-!
# Theorem R at x = 2 for Sun's weighted congruence (mo-491655.R1.H2.R1.H1)

Proves `∀ N > 0, (N : ℤ) ∣ ∑ n < N, ∑ i, j ≤ n, (40n + 14 - 10(i + j)) C(n,i)^2 C(n,j)^2 C(i+j,i) 2^(i+j)`
using an explicit 3-variable integer Laurent polynomial certificate `(U, V, Z, R)` such that:
- `R = 14 - D_u U - D_v V - D_z Z`, and
- `(40 - R) Λ + R - 10 x Λ_x = U D_u Λ + V D_v Λ + Z D_z Λ`,
yielding exact telescoping `term n = F (n + 1) - F n` with `F (n + 1) = (n + 1) * period (R * Λ^n)`.
-/

section
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

private abbrev L1 := LaurentPolynomial ℤ
private abbrev L2 := LaurentPolynomial L1
private abbrev L3 := LaurentPolynomial L2

private noncomputable def ct {R : Type} [CommRing R] : LaurentPolynomial R →+ R :=
  (Finsupp.applyAddHom (0 : ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma ct_apply {R : Type} [CommRing R] (f : LaurentPolynomial R) : ct f = f.coeff 0 := rfl

private lemma ct_intCast {R : Type} [CommRing R] (z : ℤ) : ct (z : LaurentPolynomial R) = (z : R) := by
  rw [show (z : LaurentPolynomial R) = C (z : R) by simp, ← single_eq_C, ct_apply,
    coeff_single, Finsupp.single_apply]
  simp

private lemma ct_C_right {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) :
    ct (f * C r) = ct f * r := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _

private lemma ct_C_left {R : Type} [CommRing R] (r : R) (f : LaurentPolynomial R) :
    ct (C r * f) = r * ct f := by
  rw [mul_comm, ct_C_right, mul_comm]

private lemma coeff_pos {R : Type} [CommRing R] (n i : ℕ) :
    (((1 + T 1 : LaurentPolynomial R) ^ n).coeff (i : ℤ)) = (n.choose i : R) := by
  let p : Polynomial R := (1 + Polynomial.X) ^ n
  have h : (Polynomial.toLaurent p : LaurentPolynomial R) = (1 + T 1) ^ n := by simp [p]
  rw [← h, coeff_toLaurent]
  change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) p.toFinsupp.coeff) (Nat.castEmbedding i) = _
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  exact Polynomial.coeff_one_add_X_pow R n i

private lemma shift {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) (i : ℕ) :
    ct (f * (C r * T (-(i : ℤ)))) = f.coeff i * r := by
  rw [← single_eq_C_mul_T, ct_apply, AddMonoidAlgebra.coeff_mul_single_apply]
  simp

private noncomputable def binBlock {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (1 + C u * T (-1))

private noncomputable def derivBlock {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (C u * T (-1))

private lemma block_ct {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ct (binBlock u ^ n) = ∑ i ∈ range (n + 1), (n.choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [binBlock]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)),
    add_pow (C u * T (-1)) 1, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_pow, T_pow, mul_neg_one, one_pow, mul_one]
  have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
  rw [hc]
  rw [show C u ^ i * T (-(i : ℤ)) * C (n.choose i : R) =
      C (u ^ i * (n.choose i : R)) * T (-(i : ℤ)) by rw [map_mul, map_pow]; ring,
    shift, coeff_pos]
  ring

private lemma derivBlock_ct {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * ct (derivBlock u * binBlock u ^ n) =
      ∑ i ∈ range (n + 2), (i : R) * ((n + 1).choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [derivBlock, binBlock]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)), add_pow (C u * T (-1)) 1]
  have rearrange : (1 + T 1 : LaurentPolynomial R) * (C u * T (-1)) *
      ((1 + T 1) ^ n * ∑ i ∈ range (n + 1), (C u * T (-1)) ^ i * 1 ^ (n - i) * ((n.choose i : ℕ) : LaurentPolynomial R)) =
      ∑ i ∈ range (n + 1), (1 + T 1) ^ (n + 1) *
        (C (u ^ (i + 1) * (n.choose i : R)) * T (-((i + 1 : ℕ) : ℤ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
    rw [one_pow, mul_one, hc]
    have ht : (T (-1) : LaurentPolynomial R) * T (-1) ^ i = T (-((i + 1 : ℕ) : ℤ)) := by
      rw [T_pow, mul_neg_one, ← T_add]
      congr 1
      omega
    have hpow : (C u : LaurentPolynomial R) * C u ^ i = C (u ^ (i + 1)) := by
      rw [← pow_succ', map_pow]
    calc
      (1 + T 1 : LaurentPolynomial R) * (C u * T (-1)) *
          ((1 + T 1) ^ n * ((C u * T (-1)) ^ i * C (n.choose i : R)))
        = ((1 + T 1) * (1 + T 1) ^ n) * ((C u * C u ^ i) * (T (-1) * T (-1) ^ i) * C (n.choose i : R)) := by
          rw [mul_pow]; ring
      _ = (1 + T 1) ^ (n + 1) * (C (u ^ (i + 1) * (n.choose i : R)) * T (-((i + 1 : ℕ) : ℤ))) := by
          rw [← pow_succ', hpow, ht, map_mul]; ring
  rw [rearrange, map_sum, Finset.mul_sum]
  symm
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i _
  rw [shift, coeff_pos]
  have hch := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n i)
  push_cast at hch
  calc
    ((i + 1 : ℕ) : R) * ((n + 1).choose (i + 1) : R) ^ 2 * u ^ (i + 1)
      = (((n + 1).choose (i + 1) : R) * ((i : R) + 1)) * ((n + 1).choose (i + 1) : R) * u ^ (i + 1) := by push_cast; ring
    _ = ((n : R) + 1) * (n.choose i : R) * ((n + 1).choose (i + 1) : R) * u ^ (i + 1) := by rw [← hch]
    _ = ((n + 1 : ℕ) : R) * (((n + 1).choose (i + 1) : R) * (u ^ (i + 1) * (n.choose i : R))) := by push_cast; ring

private lemma mixed_ct {R : Type} [CommRing R] (i j : ℕ) :
    ct ((1 + T 1 : LaurentPolynomial R) ^ i * (1 + T (-1)) ^ j) = ((i + j).choose i : R) := by
  have hm : (1 + T (-1) : LaurentPolynomial R) = (1 + T 1) * T (-1) := by
    rw [add_mul, one_mul, ← T_add]
    norm_num [T_zero, add_comm]
  rw [hm, mul_pow, T_pow, mul_neg_one, ← mul_assoc, ← pow_add]
  have hh := shift (R := R) ((1 + T 1) ^ (i + j)) 1 j
  simp only [map_one, one_mul, mul_one] at hh
  rw [hh, coeff_pos, Nat.choose_symm_add (a := i) (b := j)]

private noncomputable def period : L3 →+ ℤ := ct.comp (ct.comp ct)

private lemma period_intCast (z : ℤ) : period (z : L3) = z := by
  change ct (ct (ct (z : L3))) = z
  simp only [ct_intCast, Int.cast_id]

private lemma period_z_mul (c : ℤ) (f : L3) : period ((c : L3) * f) = c * period f := by
  rw [← zsmul_eq_mul, map_zsmul, smul_eq_mul]

private lemma period_nat_mul (n : ℕ) (f : L3) : period ((n : L3) * f) = (n : ℤ) * period f := by
  rw [← Int.cast_natCast n, period_z_mul]

private noncomputable def zp : L1 := 2 * (1 + T 1)
private noncomputable def zm : L1 := 2 * (1 + T (-1))
private noncomputable def lam : L3 := binBlock (C zp) * C (binBlock zm)
private noncomputable def lamX : L3 :=
  derivBlock (C zp) * C (binBlock zm) + binBlock (C zp) * C (derivBlock zm)

private noncomputable def Xterm (n i j : ℕ) : ℤ :=
  ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)

private lemma scalar_ct {R : Type} [CommRing R] (c : ℕ) (u : LaurentPolynomial R) :
    ct ((c : LaurentPolynomial R) * u) = (c : R) * ct u := by
  rw [show (c : LaurentPolynomial R) = C (c : R) by simp, ct_C_left]

private lemma period_lam_pow (n : ℕ) :
    period (lam ^ n) = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), Xterm n i j := by
  change ct (ct (ct (lam ^ n))) = _
  dsimp only [lam]
  rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n, ← map_pow, ct_C_right, block_ct]
  rw [Finset.sum_mul, map_sum, map_sum]
  apply sum_congr rfl
  intro i _
  have h1 : ((n.choose i : L2) ^ 2 * C zp ^ i) * binBlock zm ^ n =
      C ((n.choose i : L1) ^ 2 * zp ^ i) * binBlock zm ^ n := by simp
  rw [h1, ct_C_left, block_ct, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  let m := n.choose i ^ 2 * n.choose j ^ 2 * 2 ^ (i + j)
  have hm : ((n.choose i : L1) ^ 2 * zp ^ i) * ((n.choose j : L1) ^ 2 * zm ^ j) =
      (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
    simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hm, scalar_ct, mixed_ct]
  simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma period_lamX_lam_pow (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * period (lamX * lam ^ n) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), ((i : ℤ) + j) * Xterm (n + 1) i j := by
  have hsplit : lamX * lam ^ n =
      (derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1)) +
      (binBlock (C zp) ^ (n + 1)) * C (derivBlock zm * binBlock zm ^ n) := by
    dsimp only [lamX, lam]
    rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n, ← map_pow]
    simp only [pow_succ, map_mul]
    ring
  rw [hsplit, map_add, mul_add]
  have hpart1 : ((n + 1 : ℕ) : ℤ) * period ((derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1))) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), (i : ℤ) * Xterm (n + 1) i j := by
    change ((n + 1 : ℕ) : ℤ) * ct (ct (ct ((derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1))))) = _
    rw [ct_C_right]
    have hct1 : ((n + 1 : ℕ) : L2) * ct (derivBlock (C zp) * binBlock (C zp) ^ n) =
        ∑ i ∈ range (n + 2), (i : L2) * ((n + 1).choose i : L2) ^ 2 * C zp ^ i := derivBlock_ct (C zp) n
    have hmul : ((n + 1 : ℕ) : ℤ) * ct (ct (ct (derivBlock (C zp) * binBlock (C zp) ^ n) * binBlock zm ^ (n + 1))) =
        ct (ct ((((n + 1 : ℕ) : L2) * ct (derivBlock (C zp) * binBlock (C zp) ^ n)) * binBlock zm ^ (n + 1))) := by
      have hc : (((n + 1 : ℕ) : L2)) = C ((n + 1 : ℕ) : L1) := by simp
      rw [mul_assoc, hc, ct_C_left, show ((n + 1 : ℕ) : L1) = C ((n + 1 : ℕ) : ℤ) by simp, ct_C_left]
    rw [hmul, hct1, Finset.sum_mul, map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    have h1 : (i : L2) * ((n + 1).choose i : L2) ^ 2 * C zp ^ i =
        C ((i : L1) * ((n + 1).choose i : L1) ^ 2 * zp ^ i) := by simp
    rw [h1, ct_C_left, block_ct, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    let m := i * (n + 1).choose i ^ 2 * (n + 1).choose j ^ 2 * 2 ^ (i + j)
    have hm : ((i : L1) * ((n + 1).choose i : L1) ^ 2 * zp ^ i) * (((n + 1).choose j : L1) ^ 2 * zm ^ j) =
        (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
      simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hm, scalar_ct, mixed_ct]
    simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hpart2 : ((n + 1 : ℕ) : ℤ) * period ((binBlock (C zp) ^ (n + 1)) * C (derivBlock zm * binBlock zm ^ n)) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), (j : ℤ) * Xterm (n + 1) i j := by
    change ((n + 1 : ℕ) : ℤ) * ct (ct (ct (binBlock (C zp) ^ (n + 1) * C (derivBlock zm * binBlock zm ^ n)))) = _
    rw [ct_C_right, block_ct, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have h1 : ((n + 1).choose i : L2) ^ 2 * C zp ^ i = C (((n + 1).choose i : L1) ^ 2 * zp ^ i) := by simp
    rw [h1, ct_C_left]
    have hct2 : ((n + 1 : ℕ) : L1) * ct (derivBlock zm * binBlock zm ^ n) =
        ∑ j ∈ range (n + 2), (j : L1) * ((n + 1).choose j : L1) ^ 2 * zm ^ j := derivBlock_ct zm n
    have hmul : ((n + 1 : ℕ) : ℤ) * ct (((n + 1).choose i : L1) ^ 2 * zp ^ i * ct (derivBlock zm * binBlock zm ^ n)) =
        ct ((((n + 1).choose i : L1) ^ 2 * zp ^ i) * (((n + 1 : ℕ) : L1) * ct (derivBlock zm * binBlock zm ^ n))) := by
      have hc : (((n + 1 : ℕ) : L1)) = C ((n + 1 : ℕ) : ℤ) := by simp
      rw [← mul_left_comm, hc, ct_C_left]
    rw [hmul, hct2, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    let m := j * (n + 1).choose i ^ 2 * (n + 1).choose j ^ 2 * 2 ^ (i + j)
    have hm : (((n + 1).choose i : L1) ^ 2 * zp ^ i) * ((j : L1) * ((n + 1).choose j : L1) ^ 2 * zm ^ j) =
        (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
      simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hm, scalar_ct, mixed_ct]
    simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-! ### Euler derivations on L3 -/

private noncomputable def derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k ((k : R) * f.coeff k)

private lemma derivL_coeff {R : Type} [CommRing R] (f : LaurentPolynomial R) (m : ℤ) :
    (derivL f).coeff m = (m : R) * f.coeff m := by
  classical
  dsimp only [derivL]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma derivL_add {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f + g) = derivL f + derivL g := by
  ext m
  simp only [derivL_coeff, coeff_add, Finsupp.add_apply, mul_add]

private lemma derivL_zero {R : Type} [CommRing R] : derivL (0 : LaurentPolynomial R) = 0 := by
  ext m
  simp [derivL_coeff, coeff_zero]

private lemma derivL_single {R : Type} [CommRing R] (k : ℤ) (r : R) :
    derivL (single k r) = single k ((k : R) * r) := by
  ext m
  rw [derivL_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma T_eq_single {R : Type} [CommRing R] (k : ℤ) :
    (T k : LaurentPolynomial R) = single k 1 := by
  rw [single_eq_C_mul_T, map_one, one_mul]

private lemma derivL_mul {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f * g) = derivL f * g + f * derivL g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [derivL_zero]
  | add f1 f2 ih1 ih2 =>
    rw [add_mul, derivL_add, derivL_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [derivL_zero]
    | add g1 g2 ih1 ih2 =>
      rw [mul_add, derivL_add, derivL_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      ext m
      rw [single_mul_single, derivL_coeff, coeff_add,
        derivL_single, derivL_single, single_mul_single, single_mul_single,
        Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; push_cast; ring
      · simp

private lemma derivL_T {R : Type} [CommRing R] (k : ℤ) :
    derivL (T k : LaurentPolynomial R) = (k : LaurentPolynomial R) * T k := by
  conv_lhs => rw [T_eq_single]
  rw [derivL_single, mul_one, show (k : LaurentPolynomial R) = C (k : R) by simp,
    single_eq_C_mul_T]

private lemma derivL_C {R : Type} [CommRing R] (r : R) :
    derivL (C r) = 0 := by
  rw [← single_eq_C, derivL_single]
  simp

private lemma derivL_one {R : Type} [CommRing R] :
    derivL (1 : LaurentPolynomial R) = 0 := by
  rw [← map_one C]
  exact derivL_C 1

private lemma ct_derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) : ct (derivL f) = 0 := by
  rw [ct_apply, derivL_coeff]
  simp

private noncomputable def derivLHom {R : Type} [CommRing R] :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := derivL
  map_zero' := derivL_zero
  map_add' := derivL_add

private lemma derivLHom_mul {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivLHom (f * g) = derivLHom f * g + f * derivLHom g := derivL_mul f g

private lemma derivLHom_T {R : Type} [CommRing R] (k : ℤ) :
    derivLHom (T k : LaurentPolynomial R) = (k : LaurentPolynomial R) * T k := derivL_T k

private lemma derivLHom_C {R : Type} [CommRing R] (r : R) :
    derivLHom (C r) = 0 := derivL_C r

private lemma derivLHom_one {R : Type} [CommRing R] :
    derivLHom (1 : LaurentPolynomial R) = 0 := derivL_one

private noncomputable def liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k (d (f.coeff k))

private lemma liftD_coeff {R : Type} [CommRing R] (d : R →+ R)
    (f : LaurentPolynomial R) (m : ℤ) :
    (liftD d f).coeff m = d (f.coeff m) := by
  classical
  dsimp only [liftD]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma liftD_add {R : Type} [CommRing R] (d : R →+ R) (f g : LaurentPolynomial R) :
    liftD d (f + g) = liftD d f + liftD d g := by
  ext m; simp [liftD_coeff, d.map_add, coeff_add]

private lemma liftD_zero {R : Type} [CommRing R] (d : R →+ R) :
    liftD d (0 : LaurentPolynomial R) = 0 := by
  ext m; simp [liftD_coeff, coeff_zero]

private noncomputable def liftDHom {R : Type} [CommRing R] (d : R →+ R) :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := liftD d
  map_zero' := liftD_zero d
  map_add' := liftD_add d

private lemma liftD_single {R : Type} [CommRing R] (d : R →+ R) (k : ℤ) (r : R) :
    liftD d (single k r) = single k (d r) := by
  ext m
  rw [liftD_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp [map_zero]

private lemma liftD_mul {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b : R, d (a * b) = d a * b + a * d b) (f g : LaurentPolynomial R) :
    liftD d (f * g) = liftD d f * g + f * liftD d g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [liftD_zero]
  | add f1 f2 ih1 ih2 =>
    rw [add_mul, liftD_add, liftD_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [liftD_zero]
    | add g1 g2 ih1 ih2 =>
      rw [mul_add, liftD_add, liftD_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      rw [single_mul_single, liftD_single, liftD_single, liftD_single,
        single_mul_single, single_mul_single, hleib]
      ext m
      rw [coeff_add, Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp

private lemma liftD_T {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (k : ℤ) :
    liftD d (T k) = 0 := by
  rw [T_eq_single, liftD_single, hd1]; simp

private lemma liftD_C {R : Type} [CommRing R] (d : R →+ R) (r : R) :
    liftD d (C r) = C (d r) := by
  rw [← single_eq_C, ← single_eq_C, liftD_single]

private lemma liftDHom_mul {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b : R, d (a * b) = d a * b + a * d b) (f g : LaurentPolynomial R) :
    liftDHom d (f * g) = liftDHom d f * g + f * liftDHom d g := liftD_mul d hleib f g

private lemma liftDHom_T {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (k : ℤ) :
    liftDHom d (T k) = 0 := liftD_T d hd1 k

private lemma liftDHom_C {R : Type} [CommRing R] (d : R →+ R) (r : R) :
    liftDHom d (C r) = C (d r) := liftD_C d r

private lemma liftDHom_one {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) :
    liftDHom d 1 = 0 := by
  rw [← T_zero]; exact liftDHom_T d hd1 0

private lemma ct_liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    ct (liftD d f) = d (ct f) :=
  liftD_coeff d f 0

private noncomputable def Du : L3 →+ L3 := derivLHom
private noncomputable def Dv : L3 →+ L3 := liftDHom derivLHom
private noncomputable def Dz : L3 →+ L3 := liftDHom (liftDHom derivLHom)

private lemma Du_mul (f g : L3) : Du (f * g) = Du f * g + f * Du g := derivLHom_mul f g
private lemma Dv_mul (f g : L3) : Dv (f * g) = Dv f * g + f * Dv g :=
  liftDHom_mul derivLHom derivLHom_mul f g
private lemma Dz_mul (f g : L3) : Dz (f * g) = Dz f * g + f * Dz g :=
  liftDHom_mul (liftDHom derivLHom) (liftDHom_mul derivLHom derivLHom_mul) f g

private lemma period_Du (f : L3) : period (Du f) = 0 := by
  change ct (ct (ct (derivL f))) = 0
  rw [ct_derivL, map_zero, map_zero]

private lemma period_Dv (f : L3) : period (Dv f) = 0 := by
  change ct (ct (ct (liftD derivLHom f))) = 0
  rw [ct_liftD]
  change ct (ct (derivL (ct f))) = 0
  rw [ct_derivL, map_zero]

private lemma period_Dz (f : L3) : period (Dz f) = 0 := by
  change ct (ct (ct (liftD (liftDHom derivLHom) f))) = 0
  rw [ct_liftD]
  change ct (ct (liftD derivLHom (ct f))) = 0
  rw [ct_liftD]
  change ct (derivL (ct (ct f))) = 0
  exact ct_derivL _

private lemma D_mul_pow_succ (d : L3 →+ L3) (hleib : ∀ a b, d (a * b) = d a * b + a * d b)
    (P a : L3) (n : ℕ) :
    d (P * a ^ (n + 1)) = (d P * a + ((n + 1 : ℕ) : L3) * P * d a) * a ^ n := by
  have hpow : ∀ k : ℕ, d (a ^ (k + 1)) = ((k + 1 : ℕ) : L3) * d a * a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' a (k + 1), hleib, ih]
      push_cast; ring
  rw [hleib, hpow n, show a ^ (n + 1) = a * a ^ n by rw [pow_succ']]
  ring

private noncomputable def u₀ : L3 := T 1
private noncomputable def ui : L3 := T (-1)
private noncomputable def v₀ : L3 := C (T 1)
private noncomputable def vi : L3 := C (T (-1))
private noncomputable def z₀ : L3 := C (C (T 1))
private noncomputable def zi : L3 := C (C (T (-1)))

private lemma u_inv : u₀ * ui = 1 := by dsimp [u₀, ui]; rw [← T_add]; norm_num [T_zero]
private lemma v_inv : v₀ * vi = 1 := by dsimp [v₀, vi]; rw [← map_mul, ← T_add]; norm_num [T_zero]
private lemma z_inv : z₀ * zi = 1 := by dsimp [z₀, zi]; rw [← map_mul, ← map_mul, ← T_add]; norm_num [T_zero]

private lemma Du_u0 : Du u₀ = u₀ := by
  dsimp [Du, u₀]; rw [derivLHom_T]; simp
private lemma Du_ui : Du ui = -ui := by
  dsimp [Du, ui]; rw [derivLHom_T]; simp
private lemma Du_v0 : Du v₀ = 0 := derivLHom_C (T 1 : L2)
private lemma Du_vi : Du vi = 0 := derivLHom_C (T (-1) : L2)
private lemma Du_z0 : Du z₀ = 0 := derivLHom_C (C (T 1 : L1) : L2)
private lemma Du_zi : Du zi = 0 := derivLHom_C (C (T (-1) : L1) : L2)
private lemma Du_one : Du 1 = 0 := derivLHom_one

private lemma Dv_one : Dv 1 = 0 := liftDHom_one derivLHom derivLHom_one
private lemma Dv_u0 : Dv u₀ = 0 := liftDHom_T derivLHom derivLHom_one 1
private lemma Dv_ui : Dv ui = 0 := liftDHom_T derivLHom derivLHom_one (-1)
private lemma Dv_v0 : Dv v₀ = v₀ := by
  dsimp [Dv, v₀]; rw [liftDHom_C, derivLHom_T]; simp
private lemma Dv_vi : Dv vi = -vi := by
  dsimp [Dv, vi]; rw [liftDHom_C, derivLHom_T]; simp
private lemma Dv_z0 : Dv z₀ = 0 := by
  dsimp [Dv, z₀]; rw [liftDHom_C, derivLHom_C, map_zero]
private lemma Dv_zi : Dv zi = 0 := by
  dsimp [Dv, zi]; rw [liftDHom_C, derivLHom_C, map_zero]

private lemma Dz_one : Dz 1 = 0 :=
  liftDHom_one (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one)
private lemma Dz_u0 : Dz u₀ = 0 :=
  liftDHom_T (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one) 1
private lemma Dz_ui : Dz ui = 0 :=
  liftDHom_T (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one) (-1)
private lemma Dz_v0 : Dz v₀ = 0 := by
  dsimp [Dz, v₀]; rw [liftDHom_C, liftDHom_T _ derivLHom_one, map_zero]
private lemma Dz_vi : Dz vi = 0 := by
  dsimp [Dz, vi]; rw [liftDHom_C, liftDHom_T _ derivLHom_one, map_zero]
private lemma Dz_z0 : Dz z₀ = z₀ := by
  dsimp [Dz, z₀]; rw [liftDHom_C, liftDHom_C, derivLHom_T]; simp
private lemma Dz_zi : Dz zi = -zi := by
  dsimp [Dz, zi]; rw [liftDHom_C, liftDHom_C, derivLHom_T]; simp

private lemma D_nat_zero (d : L3 →+ L3) (hd1 : d 1 = 0) (n : ℕ) : d (n : L3) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih, hd1]

private lemma D_ofNat_zero (d : L3 →+ L3) (hd1 : d 1 = 0) (n : ℕ) [n.AtLeastTwo] :
    d (OfNat.ofNat n) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D_nat_zero d hd1 n

private lemma D_sq (d : L3 →+ L3) (hleib : ∀ a b, d (a * b) = d a * b + a * d b) (x : L3) :
    d (x ^ 2) = 2 * x * d x := by
  rw [sq, hleib]; ring

/-! ### Abstract Commutative Ring Polynomial Algebra for Certificate -/

private def lam_p {R : Type} [CommRing R] (u v z : R) : R :=
  (1 + u) * (u + 2 * (1 + z)) * (1 + v) * (z * v + 2 * (z + 1))

private def lamX_p {R : Type} [CommRing R] (u v z : R) : R :=
  (1 + u) * (2 * (1 + z)) * ((1 + v) * (z * v + 2 * (z + 1))) +
  (1 + u) * (u + 2 * (1 + z)) * ((1 + v) * (2 * (z + 1)))

private def DuL_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v ^ 2 * z + 3 * u ^ 2 * v * z + 2 * u ^ 2 * v + 2 * u ^ 2 * z + 2 * u ^ 2 -
  2 * v ^ 2 * z ^ 2 - 2 * v ^ 2 * z - 6 * v * z ^ 2 - 10 * v * z - 4 * v -
  4 * z ^ 2 - 8 * z - 4

private def DvL_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v ^ 2 * z - 2 * u ^ 2 * z - 2 * u ^ 2 + 2 * u * v ^ 2 * z ^ 2 +
  3 * u * v ^ 2 * z - 4 * u * z ^ 2 - 10 * u * z - 6 * u + 2 * v ^ 2 * z ^ 2 +
  2 * v ^ 2 * z - 4 * z ^ 2 - 8 * z - 4

private def DzL_p {R : Type} [CommRing R] (u v z : R) : R :=
  -2 * u ^ 2 * v - 2 * u ^ 2 + 2 * u * v ^ 2 * z ^ 2 + 6 * u * v * z ^ 2 -
  6 * u * v + 4 * u * z ^ 2 - 6 * u + 2 * v ^ 2 * z ^ 2 + 6 * v * z ^ 2 -
  4 * v + 4 * z ^ 2 - 4

private def U_p {R : Type} [CommRing R] (u v z : R) : R :=
  -u ^ 2 * v * z + 2 * u ^ 2 * v + 16 * u ^ 2 + 12 * u * v ^ 2 * z ^ 2 +
  20 * u * v * z ^ 2 + 30 * u * v * z + 6 * u * v + 32 * u * z + 48 * u +
  12 * v ^ 2 * z ^ 2 + 20 * v * z ^ 2 + 34 * v * z + 4 * v + 32 * z + 32

private def V_p {R : Type} [CommRing R] (u v z : R) : R :=
  -13 * u * v ^ 2 * z - 18 * u * v * z - 22 * u * v - 6 * u * z - 22 * u +
  6 * v ^ 2 * z ^ 2 - 16 * v ^ 2 * z + 18 * v * z ^ 2 - 36 * v * z - 32 * v +
  12 * z ^ 2 - 20 * z - 32

private def Z_p {R : Type} [CommRing R] (u v z : R) : R :=
  -6 * u ^ 2 * v ^ 2 * z - 12 * u ^ 2 * v * z - 12 * u ^ 2 * v -
  6 * u * v ^ 2 * z - 2 * u * v * z ^ 2 - 18 * u * v * z - 16 * u * v

private def R_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v * z - 14 * u ^ 2 * v - 16 * u ^ 2 + 13 * u * v ^ 2 * z +
  2 * u * v * z ^ 2 + 14 * u * v * z - 16 * u * v - 6 * u * z - 22 * u +
  6 * v ^ 2 * z ^ 2 + 16 * v ^ 2 * z + 20 * v * z ^ 2 + 34 * v * z + 4 * v +
  12 * z ^ 2 + 12 * z

private def DuU_p {R : Type} [CommRing R] (u v z : R) : R :=
  -2 * u ^ 2 * v * z + 4 * u ^ 2 * v + 32 * u ^ 2 + 12 * u * v ^ 2 * z ^ 2 +
  20 * u * v * z ^ 2 + 30 * u * v * z + 6 * u * v + 32 * u * z + 48 * u

private def DvV_p {R : Type} [CommRing R] (u v z : R) : R :=
  -26 * u * v ^ 2 * z - 18 * u * v * z - 22 * u * v + 12 * v ^ 2 * z ^ 2 -
  32 * v ^ 2 * z + 18 * v * z ^ 2 - 36 * v * z - 32 * v

private def DzZ_p {R : Type} [CommRing R] (u v z : R) : R :=
  -6 * u ^ 2 * v ^ 2 * z - 12 * u ^ 2 * v * z - 6 * u * v ^ 2 * z -
  4 * u * v * z ^ 2 - 18 * u * v * z

private lemma lam_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi)) =
      lam_p u v z := by
  dsimp [lam_p]
  calc
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi))
      = (1 + u) * (u + 2 * (1 + z) * (u * ui)) * (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma lamX_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (2 * (1 + z) * ui) * ((1 + v) * (1 + 2 * (1 + zi) * vi)) +
      (1 + u) * (1 + 2 * (1 + z) * ui) * ((1 + v) * (2 * (1 + zi) * vi))) = lamX_p u v z := by
  dsimp [lamX_p]
  calc
    (u * v * z) * ((1 + u) * (2 * (1 + z) * ui) * ((1 + v) * (1 + 2 * (1 + zi) * vi)) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * ((1 + v) * (2 * (1 + zi) * vi)))
      = (1 + u) * (2 * (1 + z) * (u * ui)) * ((1 + v) * (z * v + 2 * (z + z * zi) * (v * vi))) +
        (1 + u) * (u + 2 * (1 + z) * (u * ui)) * ((1 + v) * (2 * (z + z * zi) * (v * vi))) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DuL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * (((u * (1 + 2 * (1 + z) * ui) + (1 + u) * (-2 * (1 + z) * ui)) *
        (1 + v) * (1 + 2 * (1 + zi) * vi))) = DuL_p u v z := by
  dsimp [DuL_p]
  calc
    (u * v * z) * ((u * (1 + 2 * (1 + z) * ui) + (1 + u) * (-2 * (1 + z) * ui)) *
        (1 + v) * (1 + 2 * (1 + zi) * vi))
      = (u * (u + 2 * (1 + z) * (u * ui)) + (1 + u) * (-2 * (1 + z) * (u * ui))) *
        (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DvL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * v * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * (1 + zi) * vi)) = DvL_p u v z := by
  dsimp [DvL_p]
  calc
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * v * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * (1 + zi) * vi))
      = (1 + u) * (u + 2 * (1 + z) * (u * ui)) *
        (v * (z * v + 2 * (z + z * zi) * (v * vi)) + (1 + v) * (-2 * (z + z * zi) * (v * vi))) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DzL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (2 * z * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * zi * vi)) = DzL_p u v z := by
  dsimp [DzL_p]
  calc
    (u * v * z) * ((1 + u) * (2 * z * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * zi * vi))
      = (1 + u) * (2 * z * (u * ui)) * (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) +
        (1 + u) * (u + 2 * (1 + z) * (u * ui)) * (1 + v) * (-2 * (z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma poly_eq1 {R : Type} [CommRing R] (u v z : R) :
    -(DuU_p u v z - U_p u v z) - (DvV_p u v z - V_p u v z) - (DzZ_p u v z - Z_p u v z) +
      14 * (u * v * z) = R_p u v z := by
  dsimp [DuU_p, U_p, DvV_p, V_p, DzZ_p, Z_p, R_p]
  ring

private lemma poly_eq2 {R : Type} [CommRing R] (u v z : R) :
    40 * (u * v * z) * lam_p u v z - R_p u v z * lam_p u v z + (u * v * z) * R_p u v z -
      10 * (u * v * z) * lamX_p u v z =
    U_p u v z * DuL_p u v z + V_p u v z * DvL_p u v z + Z_p u v z * DzL_p u v z := by
  dsimp [lam_p, lamX_p, DuL_p, DvL_p, DzL_p, U_p, V_p, Z_p, R_p]
  ring

/-! ### Specialize to L3 -/

private noncomputable def uvz : L3 := u₀ * v₀ * z₀
private noncomputable def uvzi : L3 := ui * vi * zi

private lemma uvz_inv : uvz * uvzi = 1 := by
  dsimp [uvz, uvzi]
  calc
    u₀ * v₀ * z₀ * (ui * vi * zi) = (u₀ * ui) * (v₀ * vi) * (z₀ * zi) := by ring
    _ = 1 := by rw [u_inv, v_inv, z_inv]; ring

private lemma uvzi_mul_uvz : uvzi * uvz = 1 :=
  (mul_comm uvzi uvz).trans uvz_inv

private lemma eq_of_uvz_mul_eq {a b : L3} (h : uvz * a = uvz * b) : a = b := by
  have h1 := congrArg (uvzi * ·) h
  simpa only [← mul_assoc, uvzi_mul_uvz, one_mul] using h1

private lemma eq_of_uvz_sq_mul_eq {a b : L3} (h : uvz ^ 2 * a = uvz ^ 2 * b) : a = b := by
  apply eq_of_uvz_mul_eq
  apply eq_of_uvz_mul_eq
  simpa only [sq, mul_assoc] using h

private lemma lam_eq_expr :
    lam = (1 + u₀) * (1 + 2 * (1 + z₀) * ui) * (1 + v₀) * (1 + 2 * (1 + zi) * vi) := by
  dsimp [lam, binBlock, zp, zm, u₀, ui, v₀, vi, z₀, zi]
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

private lemma lamX_eq_expr :
    lamX = (1 + u₀) * (2 * (1 + z₀) * ui) * ((1 + v₀) * (1 + 2 * (1 + zi) * vi)) +
      (1 + u₀) * (1 + 2 * (1 + z₀) * ui) * ((1 + v₀) * (2 * (1 + zi) * vi)) := by
  dsimp [lamX, derivBlock, binBlock, zp, zm, u₀, ui, v₀, vi, z₀, zi]
  simp only [map_add, map_mul, map_one, map_ofNat]

private lemma lam_eq : lam = uvzi * lam_p u₀ v₀ z₀ := by
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul, lam_eq_expr]
  exact lam_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma lamX_eq : lamX = uvzi * lamX_p u₀ v₀ z₀ := by
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul, lamX_eq_expr]
  exact lamX_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Du_lam_eq : Du lam = uvzi * DuL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Du (1 + u₀) = u₀ := by rw [map_add, Du_one, Du_u0, zero_add]
  have hf2 : Du (1 + 2 * (1 + z₀) * ui) = -2 * (1 + z₀) * ui := by
    rw [map_add, Du_one, zero_add, Du_mul, Du_mul, D_ofNat_zero _ Du_one 2,
      map_add, Du_one, Du_z0, Du_ui]
    ring
  have hf3 : Du (1 + v₀) = 0 := by rw [map_add, Du_one, Du_v0, add_zero]
  have hf4 : Du (1 + 2 * (1 + zi) * vi) = 0 := by
    rw [map_add, Du_one, zero_add, Du_mul, Du_mul, D_ofNat_zero _ Du_one 2,
      map_add, Du_one, Du_zi, Du_vi]
    ring
  rw [Du_mul, Du_mul, Du_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, add_zero]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DuL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Dv_lam_eq : Dv lam = uvzi * DvL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Dv (1 + u₀) = 0 := by rw [map_add, Dv_one, Dv_u0, add_zero]
  have hf2 : Dv (1 + 2 * (1 + z₀) * ui) = 0 := by
    rw [map_add, Dv_one, zero_add, Dv_mul, Dv_mul, D_ofNat_zero _ Dv_one 2,
      map_add, Dv_one, Dv_z0, Dv_ui]
    ring
  have hf3 : Dv (1 + v₀) = v₀ := by rw [map_add, Dv_one, Dv_v0, zero_add]
  have hf4 : Dv (1 + 2 * (1 + zi) * vi) = -2 * (1 + zi) * vi := by
    rw [map_add, Dv_one, zero_add, Dv_mul, Dv_mul, D_ofNat_zero _ Dv_one 2,
      map_add, Dv_one, Dv_zi, Dv_vi]
    ring
  rw [Dv_mul, Dv_mul, Dv_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, zero_mul, zero_add]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DvL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Dz_lam_eq : Dz lam = uvzi * DzL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Dz (1 + u₀) = 0 := by rw [map_add, Dz_one, Dz_u0, add_zero]
  have hf2 : Dz (1 + 2 * (1 + z₀) * ui) = 2 * z₀ * ui := by
    rw [map_add, Dz_one, zero_add, Dz_mul, Dz_mul, D_ofNat_zero _ Dz_one 2,
      map_add, Dz_one, Dz_z0, Dz_ui]
    ring
  have hf3 : Dz (1 + v₀) = 0 := by rw [map_add, Dz_one, Dz_v0, add_zero]
  have hf4 : Dz (1 + 2 * (1 + zi) * vi) = -2 * zi * vi := by
    rw [map_add, Dz_one, zero_add, Dz_mul, Dz_mul, D_ofNat_zero _ Dz_one 2,
      map_add, Dz_one, Dz_zi, Dz_vi]
    ring
  rw [Dz_mul, Dz_mul, Dz_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DzL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private noncomputable def Ucert : L3 := uvzi * U_p u₀ v₀ z₀
private noncomputable def Vcert : L3 := uvzi * V_p u₀ v₀ z₀
private noncomputable def Zcert : L3 := uvzi * Z_p u₀ v₀ z₀
private noncomputable def Rcert : L3 := uvzi * R_p u₀ v₀ z₀

private lemma Du_uvzi : Du uvzi = -uvzi := by
  dsimp [uvzi]; rw [Du_mul, Du_mul, Du_ui, Du_vi, Du_zi]; ring

private lemma Dv_uvzi : Dv uvzi = -uvzi := by
  dsimp [uvzi]; rw [Dv_mul, Dv_mul, Dv_ui, Dv_vi, Dv_zi]; ring

private lemma Dz_uvzi : Dz uvzi = -uvzi := by
  dsimp [uvzi]; rw [Dz_mul, Dz_mul, Dz_ui, Dz_vi, Dz_zi]; ring

private lemma Du_U_num : Du (U_p u₀ v₀ z₀) = DuU_p u₀ v₀ z₀ := by
  dsimp [U_p, DuU_p]
  simp only [map_add, map_neg, Du_mul, D_sq Du Du_mul, Du_u0, Du_v0, Du_z0,
    D_ofNat_zero _ Du_one]
  ring

private lemma Dv_V_num : Dv (V_p u₀ v₀ z₀) = DvV_p u₀ v₀ z₀ := by
  dsimp [V_p, DvV_p]
  simp only [map_add, map_sub, map_neg, Dv_mul, D_sq Dv Dv_mul, Dv_u0, Dv_v0, Dv_z0,
    D_ofNat_zero _ Dv_one]
  ring

private lemma Dz_Z_num : Dz (Z_p u₀ v₀ z₀) = DzZ_p u₀ v₀ z₀ := by
  dsimp [Z_p, DzZ_p]
  simp only [map_sub, map_neg, Dz_mul, D_sq Dz Dz_mul, Dz_u0, Dz_v0, Dz_z0,
    D_ofNat_zero _ Dz_one]
  ring

private lemma eq1_cert : (14 : L3) - Du Ucert - Dv Vcert - Dz Zcert = Rcert := by
  have hU : Du Ucert = uvzi * (Du (U_p u₀ v₀ z₀) - U_p u₀ v₀ z₀) := by
    dsimp [Ucert]; rw [Du_mul, Du_uvzi]; ring
  have hV : Dv Vcert = uvzi * (Dv (V_p u₀ v₀ z₀) - V_p u₀ v₀ z₀) := by
    dsimp [Vcert]; rw [Dv_mul, Dv_uvzi]; ring
  have hZ : Dz Zcert = uvzi * (Dz (Z_p u₀ v₀ z₀) - Z_p u₀ v₀ z₀) := by
    dsimp [Zcert]; rw [Dz_mul, Dz_uvzi]; ring
  rw [hU, hV, hZ, Du_U_num, Dv_V_num, Dz_Z_num]
  dsimp [Rcert]
  apply eq_of_uvz_mul_eq
  calc
    uvz * (14 - uvzi * (DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - uvzi * (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
        uvzi * (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀))
      = (uvz * uvzi) * (-(DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
          (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀)) + 14 * uvz := by ring
    _ = -(DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
          (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀) + 14 * uvz := by rw [uvz_inv, one_mul]
    _ = R_p u₀ v₀ z₀ := poly_eq1 u₀ v₀ z₀
    _ = (uvz * uvzi) * R_p u₀ v₀ z₀ := by rw [uvz_inv, one_mul]
    _ = uvz * (uvzi * R_p u₀ v₀ z₀) := by ring

private lemma eq2_cert :
    (40 - Rcert) * lam + Rcert - 10 * lamX = Ucert * Du lam + Vcert * Dv lam + Zcert * Dz lam := by
  rw [Du_lam_eq, Dv_lam_eq, Dz_lam_eq, lam_eq, lamX_eq]
  dsimp [Ucert, Vcert, Zcert, Rcert]
  apply eq_of_uvz_sq_mul_eq
  calc
    uvz ^ 2 * ((40 - uvzi * R_p u₀ v₀ z₀) * (uvzi * lam_p u₀ v₀ z₀) + uvzi * R_p u₀ v₀ z₀ -
        10 * (uvzi * lamX_p u₀ v₀ z₀))
      = 40 * uvz * (uvz * uvzi) * lam_p u₀ v₀ z₀ - (uvz * uvzi) ^ 2 * R_p u₀ v₀ z₀ * lam_p u₀ v₀ z₀ +
        uvz * (uvz * uvzi) * R_p u₀ v₀ z₀ - 10 * uvz * (uvz * uvzi) * lamX_p u₀ v₀ z₀ := by ring
    _ = 40 * uvz * lam_p u₀ v₀ z₀ - R_p u₀ v₀ z₀ * lam_p u₀ v₀ z₀ + uvz * R_p u₀ v₀ z₀ -
        10 * uvz * lamX_p u₀ v₀ z₀ := by rw [uvz_inv]; ring
    _ = U_p u₀ v₀ z₀ * DuL_p u₀ v₀ z₀ + V_p u₀ v₀ z₀ * DvL_p u₀ v₀ z₀ +
        Z_p u₀ v₀ z₀ * DzL_p u₀ v₀ z₀ := poly_eq2 u₀ v₀ z₀
    _ = (uvz * uvzi) ^ 2 * (U_p u₀ v₀ z₀ * DuL_p u₀ v₀ z₀ + V_p u₀ v₀ z₀ * DvL_p u₀ v₀ z₀ +
        Z_p u₀ v₀ z₀ * DzL_p u₀ v₀ z₀) := by rw [uvz_inv]; ring
    _ = uvz ^ 2 * (uvzi * U_p u₀ v₀ z₀ * (uvzi * DuL_p u₀ v₀ z₀) +
        uvzi * V_p u₀ v₀ z₀ * (uvzi * DvL_p u₀ v₀ z₀) +
        uvzi * Z_p u₀ v₀ z₀ * (uvzi * DzL_p u₀ v₀ z₀)) := by ring

private noncomputable def H1_summand (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) * Xterm n i j

private noncomputable def F_tel : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℤ) * period (Rcert * lam ^ n)

private lemma H1_summand_eq_tel (n : ℕ) : H1_summand n = F_tel (n + 1) - F_tel n := by
  cases n with
  | zero =>
    have h0 : H1_summand 0 = 14 := by simp [H1_summand, Xterm]
    have hpR : period Rcert = 14 := by
      rw [← eq1_cert, map_sub, map_sub, map_sub, period_Du, period_Dv, period_Dz]
      simp only [sub_zero]
      exact period_intCast 14
    simp [h0, F_tel, hpR]
  | succ m =>
    have hs : H1_summand (m + 1) =
        (40 * ((m + 1 : ℕ) : ℤ) + 14) * period (lam ^ (m + 1)) -
        10 * (((m + 1 : ℕ) : ℤ) * period (lamX * lam ^ m)) := by
      rw [period_lam_pow (m + 1), period_lamX_lam_pow m]
      dsimp only [H1_summand]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    have htel : F_tel (m + 2) - F_tel (m + 1) =
        period ((((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) := by
      dsimp only [F_tel]
      have hl : period (((m + 2 : ℕ) : L3) * Rcert * lam ^ (m + 1)) =
          ((m + 2 : ℕ) : ℤ) * period (Rcert * lam ^ (m + 1)) := by
        rw [mul_assoc, period_nat_mul]
      have hr : period (((m + 1 : ℕ) : L3) * Rcert * lam ^ m) =
          ((m + 1 : ℕ) : ℤ) * period (Rcert * lam ^ m) := by
        rw [mul_assoc, period_nat_mul]
      rw [← hl, ← hr, ← map_sub]
      congr 1
      rw [show lam ^ (m + 1) = lam * lam ^ m by rw [pow_succ']]
      ring
    have hdiff :
        period (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m) -
        period ((((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) = 0 := by
      rw [← map_sub]
      have hpoly :
          (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m -
          (((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) =
          Du (Ucert * lam ^ (m + 1)) + Dv (Vcert * lam ^ (m + 1)) + Dz (Zcert * lam ^ (m + 1)) := by
        rw [D_mul_pow_succ Du Du_mul Ucert lam m, D_mul_pow_succ Dv Dv_mul Vcert lam m,
          D_mul_pow_succ Dz Dz_mul Zcert lam m]
        have h1' : Du Ucert + Dv Vcert + Dz Zcert = 14 - Rcert := by
          have := eq1_cert
          grind
        have h2' := eq2_cert
        have hm2 : ((m + 2 : ℕ) : L3) = ((m + 1 : ℕ) : L3) + 1 := by push_cast; ring
        rw [hm2]
        calc
          (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m -
              ((((m + 1 : ℕ) : L3) + 1) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m)
            = ((14 - Rcert) * lam + ((m + 1 : ℕ) : L3) * ((40 - Rcert) * lam + Rcert - 10 * lamX)) * lam ^ m := by ring
          _ = ((Du Ucert + Dv Vcert + Dz Zcert) * lam +
                ((m + 1 : ℕ) : L3) * (Ucert * Du lam + Vcert * Dv lam + Zcert * Dz lam)) * lam ^ m := by
              rw [h1', h2']
          _ = (Du Ucert * lam + ((m + 1 : ℕ) : L3) * Ucert * Du lam) * lam ^ m +
              (Dv Vcert * lam + ((m + 1 : ℕ) : L3) * Vcert * Dv lam) * lam ^ m +
              (Dz Zcert * lam + ((m + 1 : ℕ) : L3) * Zcert * Dz lam) * lam ^ m := by ring
      rw [hpoly, map_add, map_add, period_Du, period_Dv, period_Dz]
      ring
    have hlhs : H1_summand (m + 1) =
        period (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m) := by
      rw [hs]
      have h40 : ((40 * ((m + 1 : ℕ) : ℤ) + 14 : ℤ) : L3) = 40 * ((m + 1 : ℕ) : L3) + 14 := by
        push_cast; rfl
      have h10 : ((10 * ((m + 1 : ℕ) : ℤ) : ℤ) : L3) = 10 * ((m + 1 : ℕ) : L3) := by
        push_cast; rfl
      have ha : (40 * ((m + 1 : ℕ) : ℤ) + 14) * period (lam ^ (m + 1)) =
          period ((40 * ((m + 1 : ℕ) : L3) + 14) * lam * lam ^ m) := by
        rw [← period_z_mul (40 * ((m + 1 : ℕ) : ℤ) + 14), h40,
          show lam ^ (m + 1) = lam * lam ^ m by rw [pow_succ']]
        exact congrArg period (by ring)
      have hb : 10 * (((m + 1 : ℕ) : ℤ) * period (lamX * lam ^ m)) =
          period (10 * ((m + 1 : ℕ) : L3) * lamX * lam ^ m) := by
        rw [← mul_assoc, ← period_z_mul (10 * ((m + 1 : ℕ) : ℤ)), h10]
        exact congrArg period (by ring)
      rw [ha, hb, ← map_sub]
      exact congrArg period (by ring)
    rw [hlhs, htel]
    linarith [hdiff]

end

theorem telescope : OMA.R_mo_491655_R1_H2_R1.H1 := by
  intro N hN
  have hsum : ∑ n ∈ Finset.range N, H1_summand n = F_tel N := by
    simp_rw [H1_summand_eq_tel]
    rw [Finset.sum_range_sub F_tel N, F_tel]
    ring
  have hgoal : (∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) *
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)) =
      ∑ n ∈ Finset.range N, H1_summand n := rfl
  rw [hgoal, hsum]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact ⟨period (Rcert * lam ^ k), rfl⟩


end SunTelescoping

-- Use the moment computation in reductions/mo-491655.R1.H2.R1.lean in reverse.
noncomputable section
namespace OMA.R_mo_491655_R1_H2_R1
open Finset LaurentPolynomial AddMonoidAlgebra
open OMA.R_mo_491655_R1 (geom_newton geom_weighted choose_top choose_second central_half central_lower)
open scoped BigOperators


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem weighted_zero (p : ℕ) (pp : p.Prime)
    (hp : p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9) :
    (p : ℤ) ∣ ∑ n ∈ range p, (8 * (n : ℤ) + 5) * OMA.S_mo_491655.a n := by
  let m := p / 2
  have hm : 2*m+1=p := by dsimp [m]; omega
  let _ : Fact p.Prime := ⟨pp⟩
  -- Constant-term extraction in one Laurent variable.
  let ct {R : Type} [CommRing R]  : LaurentPolynomial R →+ R := (Finsupp.applyAddHom (0:ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have ct_apply {R : Type} [CommRing R]  (f : LaurentPolynomial R) : ct f = f.coeff 0 := rfl
  have ct_C_right {R : Type} [CommRing R]  (f : LaurentPolynomial R) (r : R) : ct (f * C r) = ct f * r := by
    rw [← single_eq_C]
    exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _
  have ct_C_left {R : Type} [CommRing R]  (r : R) (f : LaurentPolynomial R) : ct (C r * f) = r * ct f := by
    rw [mul_comm,ct_C_right,mul_comm]
  have coeff_pos {R : Type} [CommRing R]  (n i : ℕ) :
      (((1+T 1 : LaurentPolynomial R)^n).coeff (i:ℤ)) = (n.choose i:R) := by
    let p : Polynomial R := (1+Polynomial.X)^n
    have h : (Polynomial.toLaurent p : LaurentPolynomial R) = (1+T 1)^n := by simp [p]
    rw [← h,coeff_toLaurent]
    change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) p.toFinsupp.coeff) (Nat.castEmbedding i) = _
    rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
    exact Polynomial.coeff_one_add_X_pow R n i
  have shift {R : Type} [CommRing R]  (f : LaurentPolynomial R) (r : R) (i : ℕ) :
      ct (f * (C r * T (-(i:ℤ)))) = f.coeff i * r := by
    rw [← single_eq_C_mul_T,ct_apply,AddMonoidAlgebra.coeff_mul_single_apply]
    simp
  let binBlock {R : Type} [CommRing R]  (u : R) : LaurentPolynomial R := (1+T 1)*(1+C u*T (-1))
  have block_ct {R : Type} [CommRing R]  (u : R) (n : ℕ) :
      ct ((binBlock u)^n) = ∑ i ∈ range (n+1), (n.choose i:R)^2*u^i := by
    classical
    dsimp only [binBlock]; rw [mul_pow,add_comm (1:LaurentPolynomial R) (C u*T (-1)),add_pow (C u*T (-1)) 1,Finset.mul_sum,map_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_pow,T_pow,mul_neg_one,one_pow,mul_one]
    have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
    rw [hc]
    rw [show C u ^ i * T (-(i:ℤ)) * C (n.choose i:R) =
        C (u^i*(n.choose i:R))*T (-(i:ℤ)) by rw [map_mul,map_pow]; ring,shift,coeff_pos]
    ring
  have mixed_ct {R : Type} [CommRing R]  (i j : ℕ) :
      ct ((1+T 1 : LaurentPolynomial R)^i * (1+T (-1))^j) = ((i+j).choose i : R) := by
    have hm : (1+T (-1) : LaurentPolynomial R) = (1+T 1)*T (-1) := by
      rw [add_mul,one_mul,← T_add]
      norm_num [T_zero,add_comm]
    rw [hm,mul_pow,T_pow,mul_neg_one,← mul_assoc,← pow_add]
    have hh := shift (R:=R) ((1+T 1)^ (i+j)) 1 j
    simp only [map_one,one_mul,mul_one] at hh
    rw [hh,coeff_pos]
    rw [Nat.choose_symm_add (a:=i) (b:=j)]
  let zp  : LaurentPolynomial ℤ := 2*(1+T 1)
  let zm  : LaurentPolynomial ℤ := 2*(1+T (-1))
  -- The coefficient of x⁰y⁰z⁰ in this Laurent polynomial to the n-th power is the original aₙ(2).
  let lambda  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) := binBlock (C zp) * C (binBlock zm)
  let period  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+ ℤ := ct.comp (ct.comp ct)
  have scalar_ct  {R : Type} [CommRing R] (c : ℕ) (u : LaurentPolynomial R) :
      ct ((c:LaurentPolynomial R)*u) = (c:R)*ct u := by
    rw [show (c:LaurentPolynomial R)=C (c:R) by simp,ct_C_left]
  have oneLayer  (n : ℕ) :
    ct (lambda^n) = ∑ i ∈ range (n+1),
      C ((n.choose i:LaurentPolynomial ℤ)^2*zp^i) * (binBlock zm)^n := by
    dsimp only [lambda]; rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n,← map_pow,ct_C_right,block_ct,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    simp
  have period_eq  (n : ℕ) : period (lambda^n) = OMA.S_mo_491655.a n := by
    change ct (ct (ct (lambda^n))) = _
    rw [oneLayer,map_sum,map_sum,OMA.S_mo_491655.a]
    apply sum_congr rfl
    intro i _
    rw [ct_C_left,block_ct,Finset.mul_sum,map_sum]
    apply sum_congr rfl
    intro j _
    let m := n.choose i^2 * n.choose j^2 * 2^(i+j)
    have hm : ((n.choose i:LaurentPolynomial ℤ)^2*zp^i)*((n.choose j:LaurentPolynomial ℤ)^2*zm^j) =
        (m:LaurentPolynomial ℤ)*((1+T 1)^i * (1+T (-1))^j) := by
      simp only [m,zp,zm,mul_pow,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
    rw [hm,scalar_ct,mixed_ct]
    simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  let moment  (k : ℕ) : ℤ := period ((lambda-1)^k)
  have sum_exact  (p : ℕ) :
      ∑ n ∈ range p, OMA.S_mo_491655.a n =
      ∑ k ∈ range p, (p.choose (k+1):ℤ)*moment k := by
    simp_rw [← period_eq]
    rw [← map_sum,geom_newton lambda p,map_sum]
    apply sum_congr rfl
    intro k _
    simpa only [moment,nsmul_eq_mul,Nat.cast_mul] using
      period.map_nsmul (p.choose (k+1)) ((lambda-1)^k)
  -- Swap two Laurent variables while preserving their joint constant coefficient.
  let swapL {R : Type} [CommRing R]  : LaurentPolynomial (LaurentPolynomial R) ≃+* LaurentPolynomial (LaurentPolynomial R) :=
    (AddMonoidAlgebra.curryRingEquiv (R:=R) (M:=ℤ) (N:=ℤ)).symm.trans
      ((AddMonoidAlgebra.domCongr R R (AddEquiv.prodComm : (ℤ×ℤ) ≃+ (ℤ×ℤ))).toRingEquiv.trans
        AddMonoidAlgebra.curryRingEquiv)
  have swap_single {R : Type} [CommRing R]  (i j : ℤ) (v : R) :
      swapL (single i (single j v)) = single j (single i v) := by
    simp [swapL,-single_eq_C_mul_T]
  have at_swap {R : Type} [CommRing R]  (f : LaurentPolynomial (LaurentPolynomial R)) (i j : ℤ) :
      (((swapL f).coeff i).coeff j) = (f.coeff j).coeff i := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single a u =>
      induction u using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g h hg hh => simpa only [AddMonoidAlgebra.single_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using congrArg₂ (·+·) hg hh
      | single b r =>
        rw [swap_single]
        simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
        by_cases bi : b=i <;> by_cases aj : a=j <;> simp [bi,aj,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single]
  have swap_T {R : Type} [CommRing R]  (i : ℤ) : swapL (T i : LaurentPolynomial (LaurentPolynomial R)) = C (T i) := by
    change swapL (single i (single 0 1)) = single 0 (single i 1)
    exact swap_single ..
  have swap_CT {R : Type} [CommRing R]  (i : ℤ) : swapL (C (T i) : LaurentPolynomial (LaurentPolynomial R)) = T i := by
    change swapL (single 0 (single i 1)) = single i (single 0 1)
    exact swap_single ..
  have swap_CC {R : Type} [CommRing R]  (r : R) : swapL (C (C r)) = C (C r) := swap_single 0 0 r
  let innerSwap  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+* LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) :=
    AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom
  have inner_C  (f : LaurentPolynomial (LaurentPolynomial ℤ)) : innerSwap (C f) = C (swapL f) := by
    exact AddMonoidAlgebra.mapRingHom_single ..
  have inner_T  (i : ℤ) : innerSwap (T i) = T i := by
    simp [innerSwap,T,-single_eq_C_mul_T]
  let rotateV  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+* LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) := swapL.toRingHom.comp innerSwap
  have rotate_period  (f) : period (rotateV f) = period f := by
    change ((((swapL (innerSwap f)).coeff 0).coeff 0).coeff 0) = _
    rw [at_swap]
    change (((AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom f).coeff 0).coeff 0).coeff 0 = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact at_swap _ _ _
  -- In the outer variable z only the exponents −1, 0 and 1 occur.
  let tri {R : Type} [CommRing R]  (a b c : R) : LaurentPolynomial R := C a + (C b*T 1 + C c*T (-1))
  have ct_mono {R : Type} [CommRing R]  (r : R) (v : ℤ) :
      ct (C r*T v) = if v=0 then r else 0 := by
    rw [← single_eq_C_mul_T,ct_apply]
    exact Finsupp.single_apply
  have pairTerm {R : Type} [CommRing R]  (b c : R) (m i : ℕ) (hi : i ≤ m) :
      ct ((C b*T 1)^i * (C c*T (-1))^(m-i) * (m.choose i : LaurentPolynomial R)) =
      if 2*i=m then (m.choose i:R)*(b*c)^i else 0 := by
    have hc : ((m.choose i : ℕ) : LaurentPolynomial R) = C (m.choose i : R) := by simp
    have z : ((m-i : ℕ):ℤ) = (m:ℤ)-i := Nat.cast_sub hi
    rw [hc]
    have he : (C b*T 1)^i * (C c*T (-1))^(m-i)*C (m.choose i:R) =
        C ((m.choose i:R)*b^i*c^(m-i))*T ((i:ℤ)-(m-i:ℕ)) := by
      simp only [mul_pow,T_pow,mul_one,mul_neg_one,T_sub,map_mul,map_pow]
      ring
    rw [he,ct_mono]
    by_cases hm : 2*i=m
    · have hzero : (i:ℤ)-(m-i:ℕ)=0 := by omega
      rw [if_pos hzero,if_pos hm,show m-i=i by omega,mul_pow]
      ring
    · rw [if_neg (by omega),if_neg hm]
  have sided {R : Type} [CommRing R]  (b c : R) (m : ℕ) :
      ct ((C b*T 1+C c*T (-1))^m) =
        if 2*(m/2)=m then (m.choose (m/2):R)*(b*c)^(m/2) else 0 := by
    rw [add_pow,map_sum]
    rw [sum_eq_single (m/2)]
    · exact pairTerm _ _ _ _ (Nat.div_le_self _ _)
    · intro i hi hne
      rw [pairTerm _ _ _ _ (by simpa using hi),if_neg (by omega)]
    · simp [Nat.lt_succ_of_le (Nat.div_le_self m 2)]
  have tri_ct {R : Type} [CommRing R]  (a b c : R) (n : ℕ) :
      ct ((tri a b c)^n) =
        ∑ j ∈ range (n/2+1),
          (n.choose (2*j):R)*(Nat.centralBinom j:R)*(b*c)^j*a^(n-2*j) := by
    dsimp only [tri]; rw [add_comm,add_pow,map_sum]
    let f (m : ℕ) : R := (if 2*(m/2)=m then (m.choose (m/2):R)*(b*c)^(m/2) else 0)*a^(n-m)*(n.choose m:R)
    trans ∑ m ∈ range (n+1), f m
    · apply sum_congr rfl
      intro m _
      have hc : ((n.choose m:ℕ):LaurentPolynomial R)=C (n.choose m:R) := by simp
      rw [hc,ct_C_right,← map_pow,ct_C_right,sided]
    · symm
      apply Finset.sum_bij_ne_zero (fun j _ _ => 2*j)
      · intro j hj _; simp only [mem_range] at *; omega
      · intro i _ _ j _ _ e; omega
      · intro m hm hn
        have he : 2*(m/2)=m := by
          by_contra h
          simp [f,h] at hn
        exact ⟨m/2,by simp only [mem_range] at *; omega,by
          intro h
          apply hn
          simp only [f,if_pos he]
          rw [← he] at *
          simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)] at *
          simpa [Nat.centralBinom,mul_assoc,mul_comm,mul_left_comm] using h,he⟩
      · intro j hj _
        dsimp [f]
        simp [Nat.centralBinom,mul_comm,mul_left_comm]
  -- Collect the z-coefficients of Λ−1 in the remaining variables x and y.
  let xU  : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*(1+2*T (-1))
  let xV  : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*2*T (-1)
  let yU  : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*(1+2*T (-1)))
  let yV  : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*2*T (-1))
  let mid  : LaurentPolynomial (LaurentPolynomial ℤ) := xU*yU+xV*yV-1
  let high  : LaurentPolynomial (LaurentPolynomial ℤ) := xV*yU
  let low  : LaurentPolynomial (LaurentPolynomial ℤ) := xU*yV
  have cross  {R : Type} [CommRing R] (A B D E : R) :
      (C A+C B*T 1)*(C D+C E*T (-1))-1 =
        tri (A*D+B*E-1) (B*D) (A*E) := by
    have h : (T 1:LaurentPolynomial R)*T (-1)=1 := by rw [← T_add]; norm_num [T_zero]
    have hb : C B*T 1*(C E*T (-1)) = C B*C E := by
      calc
        _ = C B*C E*(T 1*T (-1)) := by ring
        _ = _ := by rw [h,mul_one]
    rw [add_mul,mul_add,mul_add,hb]
    simp only [tri,map_sub,map_add,map_mul,map_one]
    ring
  have rotate_lambda  : rotateV (lambda-1) = tri mid high low := by
    have hrot : rotateV (lambda-1) =
        (C xU+C xV*T 1)*(C yU+C yV*T (-1))-1 := by
      simp only [rotateV,RingHom.comp_apply,lambda,map_sub,map_mul,map_one,binBlock,map_add,inner_C,inner_T,
         zp,zm,map_ofNat,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,swap_T,swap_CT,swap_CC,
         xU,xV,yU,yV]
      ring
    rw [hrot,cross]
  let m2  (n : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) :=
    ∑ j ∈ Finset.range (n/2+1),
      (n.choose (2*j):LaurentPolynomial (LaurentPolynomial ℤ))*(Nat.centralBinom j:LaurentPolynomial (LaurentPolynomial ℤ))*(high*low)^j*mid^(n-2*j)
  have moment_plane  (n : ℕ) :
      period ((lambda-1)^n) = ct (ct (m2 n)) := by
    rw [← rotate_period, map_pow,rotate_lambda]
    change ct (ct (ct ((tri mid high low)^n))) = _
    rw [tri_ct]
  -- The moments at p−1 and p−2 collapse to powers of the trinomial discriminant.
  have disc_top  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
      (m : ℕ) (hm : 2*m+1=p) (a b c : R) :
      ct ((tri a b c)^(p-1)) = (a^2-4*b*c)^m := by
    rw [tri_ct,show p-1=2*m by omega]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [show a^2-4*b*c=(-4*(b*c))+a^2 by ring,add_pow]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by simpa using hj
    have ht := congrArg (algebraMap (ZMod p) R) (choose_top (p:=p) (2*j) (by omega))
    have hc := congrArg (algebraMap (ZMod p) R) (central_half m hm j hjm)
    rw [show p-1=2*m by omega] at ht
    simp only [map_natCast,map_mul,map_pow,map_neg,map_one,map_ofNat,pow_mul,neg_one_sq,one_pow] at ht hc
    rw [ht,hc]
    rw [show 2*m-2*j=2*(m-j) by omega,pow_mul,mul_pow]
    ring
  have disc_second  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
      (m : ℕ) (hm : 2*m+1=p) (a b c : R) :
      ct ((tri a b c)^(p-2)) = a*(a^2-4*b*c)^(m-1) := by
    have hp := (Fact.out : p.Prime).two_le
    have hh : (p-2)/2=m-1 := by omega
    rw [tri_ct,hh,show a^2-4*b*c=(-4*(b*c))+a^2 by ring,add_pow,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j < m := by simp only [mem_range] at hj; omega
    have ht := congrArg (algebraMap (ZMod p) R) (choose_second (p:=p) (2*j) (by omega))
    have hc := congrArg (algebraMap (ZMod p) R) (central_lower m hm j hjm)
    simp only [map_natCast,map_pow,map_neg,map_one,map_ofNat,map_mul,map_add,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,Nat.cast_ofNat,pow_mul,neg_one_sq,one_pow,one_mul] at ht hc
    rw [ht,hc,show p-2-2*j=2*(m-1-j)+1 by omega,pow_succ,pow_mul,mul_pow]
    ring
  let Lmap  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
      LaurentPolynomial R →+* LaurentPolynomial S := AddMonoidAlgebra.mapRingHom ℤ f
  have ct_map  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : LaurentPolynomial R) :
      ct (Lmap f v) = f (ct v) := AddMonoidAlgebra.coeff_mapRingHom ..
  have map_tri  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b c : R) :
      Lmap f (tri a b c) = tri (f a) (f b) (f c) := by
    have hc (v : R) : Lmap f (C v)=C (f v) := AddMonoidAlgebra.mapRingHom_single ..
    have ht (i : ℤ) : Lmap f (T i)=T i := by simp [Lmap,T,-single_eq_C_mul_T]
    simp [tri,map_add,map_mul,hc,ht]
  -- Reduce the integer coefficients modulo p before extracting the constant term.
  let red  (p : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial (ZMod p)) := Lmap (Lmap (Int.castRingHom _))
  have plane_ct_red  (p : ℕ) (v : LaurentPolynomial (LaurentPolynomial ℤ)) :
      ct (ct (red p v)) = ((ct (ct v):ℤ):ZMod p) := by
    dsimp only [red]; rw [ct_map,ct_map]; rfl
  have period_eval  (p : ℕ) (n : ℕ) :
      ((OMA.S_mo_491655.a n:ℤ):ZMod p) =
        ct (ct (ct ((tri (red p mid) (red p high) (red p low)+1)^n))) := by
    rw [← period_eq,← rotate_period,map_pow]
    have he : rotateV lambda = tri mid high low+1 := by
      have hh := rotate_lambda
      rw [map_sub,map_one] at hh
      linear_combination hh
    rw [he]
    let v := (tri mid high low+1)^n
    change ((ct (ct (ct v)):ℤ):ZMod p) = _
    rw [← plane_ct_red,← ct_map (red p) v]
    simp only [v,map_pow,map_add,map_one,map_tri]
  let delta  : LaurentPolynomial (LaurentPolynomial ℤ) := mid^2-4*high*low
  have weighted_exact  (p m : ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
      (∑ n ∈ range p, (8*(n:ℤ)+5)*OMA.S_mo_491655.a n : ℤ) ≡
        -3*ct (ct (delta^m))-8*ct (ct (mid*delta^(m-1))) [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    let R := LaurentPolynomial (LaurentPolynomial (LaurentPolynomial (ZMod p)))
    let U : R := tri (red p mid) (red p high) (red p low)
    let eval := Polynomial.eval₂RingHom (algebraMap (ZMod p) R) (U+1)
    let ctt : R →+ ZMod p := ct.comp (ct.comp ct)
    have ex : eval Polynomial.X = U+1 := Polynomial.eval₂_X ..
    have hu : U+1-1=U := by abel
    have eq := congrArg eval (geom_weighted p)
    change eval _ = eval _ at eq
    simp only [map_sum,map_mul,map_add,map_natCast,map_ofNat,map_sub,map_one,map_neg,map_pow,ex,hu] at eq
    have transfer (n : ℕ) :
        ctt ((8*(n:R)+5)*(U+1)^n) = (8*(n:ZMod p)+5) * (OMA.S_mo_491655.a n:ZMod p) := by
      have hct : (OMA.S_mo_491655.a n : ZMod p) = ctt ((U+1)^n) := period_eval p n
      rw [hct]
      have hs := ctt.map_nsmul (8*n+5) ((U+1)^n)
      simpa only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hs
    have hw := congrArg ctt eq
    simp only [map_sum,transfer,map_sub] at hw
    have sz (k : ℤ) (v : R) : ctt ((k:R)*v) = (k:ZMod p) * ctt v := by
      simpa only [zsmul_eq_mul] using ctt.map_zsmul k v
    have top : ctt (U^(p-1)) = ((ct (ct (delta^m)):ℤ):ZMod p) := by
      change ct (ct (ct ((tri _ _ _)^(p-1)))) = _
      rw [disc_top m hm,← plane_ct_red]
      simp [delta,map_ofNat]
    have lower : ctt (U^(p-2)) = ((ct (ct (mid*delta^(m-1))):ℤ):ZMod p) := by
      change ct (ct (ct ((tri _ _ _)^(p-2)))) = _
      rw [disc_second m hm,← plane_ct_red]
      simp [delta,map_ofNat]
    have s3 := sz (-3) (U^(p-1))
    have s8 := sz 8 (U^(p-2))
    norm_num only [Int.cast_neg,Int.cast_ofNat] at s3 s8
    rw [s3,s8,top,lower] at hw
    exact hw

  have w := weighted_exact p m hm
  exact Int.modEq_zero_iff_dvd.mp (w.trans (MO491655.H2 p m pp hm hp))

theorem isolate : H2 := by
  intro p pp hp
  have e : 5 * ∑ n ∈ range p, (8 * (n : ℤ) + 5) * OMA.S_mo_491655.a n =
      (∑ n ∈ Finset.range p, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) * ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)) +
      ∑ n ∈ Finset.range p, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (11 + 10 * ((i : ℤ) + j)) * ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ) := by
    simp only [OMA.S_mo_491655.a, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
    ring
  have h := dvd_mul_of_dvd_right (weighted_zero p pp hp) (5 : ℤ)
  rw [e] at h
  exact (dvd_add_right (SunTelescoping.telescope p pp.pos)).mp h

end OMA.R_mo_491655_R1_H2_R1
end

theorem OMA.solution : OMA.R_mo_491655_R1_H2_R1.H2 :=
  OMA.R_mo_491655_R1_H2_R1.isolate
