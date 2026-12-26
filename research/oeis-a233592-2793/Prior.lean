import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
-- Definitions by Sudharsan Rajendiran; orbit and periodicity lemmas from @MonMothma1ABY, R3.
namespace OMA.S_oeis_a233592

/-- The complete quotients of the Blazys expansion of `sqrt k`. -/
noncomputable def r (k : ℕ) : ℕ → ℝ
  | 0 => Real.sqrt k
  | i + 1 => (⌊r k i⌋ : ℝ) / (r k i - ⌊r k i⌋)

/-- The Blazys coefficients `b i = c(i+1)` of `sqrt k`. -/
noncomputable def b (k i : ℕ) : ℤ := ⌊r k i⌋

end OMA.S_oeis_a233592
namespace Sykora
open OMA.S_oeis_a233592

theorem orbit {k : ℕ} (hk : 1≤k) (hns : ¬IsSquare k) (i : ℕ) :
    Irrational (r k i) ∧ 1 ≤ r k i := by
  induction i with
  | zero =>
    exact ⟨irrational_sqrt_natCast_iff.mpr hns, (Real.one_le_sqrt.mpr (by exact_mod_cast hk))⟩
  | succ i ih =>
    let a : ℤ := ⌊r k i⌋
    have h1 : 1 ≤ a := Int.le_floor.mpr (by simpa using ih.2)
    have hpos : (0:ℝ) < a := by exact_mod_cast (by omega : 0<a)
    have hne := ih.1.ne_int a
    have hdiff : 0 < r k i - a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne))
    have hu : r k i - a < 1 := by have h : r k i < (a:ℝ)+1 := Int.lt_floor_add_one _; linarith
    change Irrational ((a:ℝ)/(r k i-a)) ∧ 1≤(a:ℝ)/(r k i-a)
    refine ⟨?_,(le_div_iff₀ hdiff).mpr ?_⟩
    · simpa using ((ih.1.sub_intCast a).ratCast_div (q:=(a:ℚ)) (by exact_mod_cast (ne_of_gt (by omega : 0<a))))
    · have : (1:ℝ) ≤ a := by exact_mod_cast h1
      linarith

theorem periodic_fixed {k s : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i ≥ s, b k (i+p)=b k i) : r k (s+1)=r k s := by
  have hmon : Monotone (b k) := monotone_nat_of_le_succ (by
    intro i
    have h := orbit hk hs i
    have de : 0<r k i-(b k i) :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (h.1.ne_int _).symm)
    have upper : r k i < (b k i)+1 := Int.lt_floor_add_one _
    have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (show 0≤b k i from Int.le_floor.mpr (by simpa using le_trans zero_le_one h.2))
    apply Int.le_floor.mpr
    change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
    exact (le_div_iff₀ de).mpr (by nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]))
  obtain ⟨p,hp,H⟩ := per
  have seq (j:ℕ) : b k (s+j*p)=b k s := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
  have eq (j:ℕ) : b k (s+j)=b k s :=
    le_antisymm (calc b k (s+j) ≤ b k (s+j*p) := hmon (by nlinarith)
                      _ = b k s := seq j) (hmon (by omega))
  let z (j:ℕ) := r k (s+j)
  let A:ℝ := b k s
  have pos (i:ℕ) : 1 ≤ z i := (orbit hk hs _).2
  have bounds (j:ℕ) : A ≤ z j ∧ z j < A+1 := by
    have hh : (b k (s+j):ℝ)=A := by rw [eq]
    exact ⟨hh ▸ Int.floor_le (z j), hh ▸ Int.lt_floor_add_one (z j)⟩
  have step (j:ℕ) : z (j+1)*(z j-A)=A := by
    have gap : z j ≠ (b k (s+j):ℝ) := (orbit hk hs _).1.ne_int _
    rw [eq] at gap
    change ((b k (s+j):ℝ)/(r k (s+j)-(b k (s+j):ℝ)))*(z j-A)=A
    rw [eq]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr gap)
  let E (i:ℕ) := |z i-z (i+1)|
  have incre (j:ℕ) : 2*E j ≤ E (j+1) := by
    have h0:=step j
    have h1:=step (j+1)
    have rel : (z j-z (j+1))*(z (j+2)+1)= -(z (j+1)-z (j+2)) := by
      apply (mul_right_cancel₀ (ne_of_gt (show 0<z (j+1) by linarith [pos (j+1)])))
      linear_combination (z (j+2)+1)*h0 - (z (j+1)+1)*h1
    have q := congrArg abs rel
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤z (j+2)+1 by linarith [pos (j+2)])] at q
    change 2*|z j-z (j+1)| ≤ |z (j+1)-z (j+2)|
    rw [←q]
    nlinarith [mul_nonneg (abs_nonneg (z j-z (j+1))) (show 0≤z (j+2)-1 by linarith [pos (j+2)])]
  have nz : E 0=0 := by
    by_contra h0
    have h : 0<E 0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have low (j:ℕ) : ((j:ℝ)+1)*E 0 ≤ E j := by
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        nlinarith [incre j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.le]
    obtain ⟨j,hj⟩:=exists_nat_gt (1/E 0)
    have too := (div_lt_iff₀ h).mp hj
    have hi : E j < 1 := abs_lt.mpr ⟨by linarith [(bounds j).1,(bounds (j+1)).2],by linarith [(bounds j).2,(bounds (j+1)).1]⟩
    linarith [low j]
  exact (sub_eq_zero.mp (abs_eq_zero.mp nz)).symm


theorem fixed_quad {k i : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (P : ∃ p > 0, ∀ j ≥ i, b k (j+p)=b k j) :
    (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) 1 (-(b k i)) (-(b k i)) (r k i) := by
  have F := periodic_fixed hk hs P
  change (b k i:ℝ)/(r k i-(b k i:ℝ))=r k i at F
  have h := (div_eq_iff (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))).mp F
  dsimp only
  push_cast
  linarith only [h]

theorem digit_pos {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) : 0 < b k i := by
  have hh : (1:ℤ) ≤ b k i := Int.le_floor.mpr (by simpa using (orbit hk hs i).2)
  omega

end Sykora
