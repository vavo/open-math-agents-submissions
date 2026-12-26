import Prior
namespace Trial
open OMA.S_oeis_a233592 Sykora
structure Form where
  u : ℤ
  v : ℤ
  w : ℤ
def step (a : Form) (t : ℤ) : Form :=
  ⟨a.w+t*(2*a.v-t*a.u), t*(t*a.u-a.v), t^2*a.u⟩
noncomputable def atDigit (k : ℕ) : ℕ → Form
  | 0 => ⟨1,0,k⟩
  | i+1 => step (atDigit k i) (b k i)

theorem equation {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) :
    let a := atDigit k i
    (a.u:ℝ) * r k i ^ 2 = 2 * a.v * r k i + a.w := by
  induction i with
  | zero =>
    simp [atDigit,r,Real.sq_sqrt]
  | succ i ih =>
    let a := atDigit k i
    let t := b k i
    have hn : r k i - (t:ℝ) ≠ 0 := sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _)
    change (a.u:ℝ) * r k i ^ 2 = 2 * a.v * r k i + a.w at ih
    change ((step a t).u:ℝ) * ((t:ℝ)/(r k i-t))^2 =
      2 * (step a t).v * ((t:ℝ)/(r k i-t)) + (step a t).w
    dsimp only [step]
    push_cast
    field_simp
    linear_combination -(t:ℝ)^2 * ih

theorem linear_zero {z : ℝ} (hz : Irrational z) (a c : ℤ)
    (eq : (a:ℝ)*z + c = 0) : a = 0 ∧ c = 0 := by
  have h : a = 0 := by
    by_contra hn
    apply hz.ne_rat (-(c:ℚ)/a)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn : (a:ℝ) ≠ 0)).mpr
    linarith
  subst a
  simpa using eq

theorem tail {k i : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ j ≥ i+1, b k (j+p)=b k j) :
    let a := atDigit k i
    let t := b k i
    t*a.u=2*a.v ∧ b k (i+1)*a.w=t^2*a.u := by
  let a := atDigit k i
  let t := b k i
  let q := b k (i+1)
  have h := fixed_quad hk hs per
  have hn : r k i - (t:ℝ) ≠ 0 := sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _)
  change ((1:ℤ):ℝ) * ((t:ℝ)/(r k i-t))^2 + ((-q:ℤ):ℝ) * ((t:ℝ)/(r k i-t)) + ((-q:ℤ):ℝ)=0 at h
  push_cast at h
  field_simp at h
  have he : (a.u:ℝ) * r k i ^ 2 = 2*a.v*r k i + a.w := equation hk hs i
  have eq : ((q*(t*a.u-2*a.v):ℤ):ℝ)*r k i + ((t^2*a.u-q*a.w:ℤ):ℝ) = 0 := by
    push_cast
    linear_combination (a.u:ℝ)*h + (q:ℝ)*he
  obtain ⟨e,f⟩ := linear_zero (orbit hk hs i).1 _ _ eq
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (digit_pos hk hs _).ne'),
    (sub_eq_zero.mp f).symm⟩
#print axioms tail
end Trial
