import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace Layer
noncomputable section

def avg : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, f, _ => f 0
  | n + 1, f, p => (1-p) * avg n f p + p * avg n (fun i => f (i+1)) p

def diff (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

lemma sub (n : ℕ) (f g : ℕ → ℝ) (p : ℝ) :
    avg n (fun i => f i - g i) p = avg n f p - avg n g p := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ih]
    ring

lemma deriv (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (avg (n+1) f) (((n:ℝ)+1) * avg n (diff f) p) p := by
  have d := hasDerivAt_id' p
  induction n generalizing f with
  | zero =>
    refine (((d.const_sub 1).mul_const (f 0)).add (d.mul_const (f 1))).congr_deriv ?_
    simp [avg, diff]; ring
  | succ n ih =>
    have h := ((d.const_sub 1).mul (ih f)).add (d.mul (ih (fun i => f (i+1))))
    change HasDerivAt (fun x => (1-x)*avg (n+1) f x+x*avg (n+1) (fun i => f (i+1)) x) _ _
    refine h.congr_deriv ?_
    symm
    have eq : avg (n+1) (diff f) p = avg (n+1) (fun i => f (i+1)) p - avg (n+1) f p :=
      sub _ _ _ _
    push_cast
    have e : diff (fun i => f (i+1)) = fun i => diff f (i+1) := rfl
    rw [e]
    simp only [avg] at eq ⊢
    linear_combination eq

lemma le (n : ℕ) (f : ℕ → ℝ) {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (c : ℝ) (hf : ∀ k ≤ n, f k ≤ c) : avg n f p ≤ c := by
  induction n generalizing f with
  | zero => exact hf 0 le_rfl
  | succ n ih =>
    rw [avg]
    have x := ih f fun k hk => hf k (by omega)
    have y := ih (fun i => f (i+1)) fun k hk => hf (k+1) (by omega)
    nlinarith

lemma size (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    avg (n+1) (fun k => (k:ℝ) * f k) p =
      ((n:ℝ)+1) * p * avg n (fun k => f (k+1)) p := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih =>
    have aux : avg (n+1) (fun i => ((i:ℝ)+1)*f (i+1)) p =
        avg (n+1) (fun i => (i:ℝ)*f (i+1)) p + avg (n+1) (fun i => f (i+1)) p := by
      apply sub_eq_iff_eq_add.mp
      rw [← sub]
      congr 2
      ext i
      ring
    rw [avg]
    push_cast
    rw [aux, ih f, ih (fun i => f (i+1))]
    simp only [avg]
    ring

lemma rest (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    avg (n+1) (fun k => ((n:ℝ)+1-k) * f k) p =
      ((n:ℝ)+1) * (1-p) * avg n f p := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih =>
    have aux : avg (n+1) (fun i => ((n:ℝ)+1+1-i)*f i) p =
        avg (n+1) (fun i => ((n:ℝ)+1-i)*f i) p + avg (n+1) f p := by
      apply sub_eq_iff_eq_add.mp
      rw [← sub]
      congr 2
      ext i
      ring
    rw [avg]
    push_cast
    rw [aux, ih f]
    simp only [add_sub_add_right_eq_sub]
    rw [ih (fun i => f (i+1))]
    simp only [avg]
    ring

lemma curvature (n : ℕ) (f : ℕ → ℝ) {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (hf : ∀ k ≤ n, ((k:ℝ)+1) * ((n:ℝ)+1-k) * f k ≤ (n:ℝ)+2) :
    ((n:ℝ)+1) * (p * (1-p)) * avg n f p ≤ 1 := by
  let g := fun i : ℕ => ((n:ℝ)+2-i) * f (i-1)
  have h0 : avg (n+2) (fun i => (i:ℝ)*g i) p ≤ (n:ℝ)+2 := by
    apply le _ _ h h'
    rintro (_|i) hi
    · simp; positivity
    · dsimp [g]
      push_cast
      by_cases hi' : i ≤ n
      · convert hf i hi' using 1
        ring
      · have : i = n+1 := by omega
        subst i
        push_cast
        simpa [show (n:ℝ)+2-(n+1+1) = 0 by ring] using (by positivity : (0:ℝ) ≤ ↑n+2)
  rw [size] at h0
  have he : (fun i => g (i+1)) = fun i : ℕ => ((n:ℝ)+1-i)*f i := by
    ext i
    simp only [g, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [he, rest] at h0
  push_cast at h0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+2)
  linarith only [h0]

theorem criterion (n : ℕ) (g : ℕ → ℝ)
    (hg : ∀ k ≤ n, ((k:ℝ)+1) * ((n:ℝ)+1-k) * (-diff (diff g) k) ≤ (n:ℝ)+2) :
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun x => ((n:ℝ)+2)*Real.binEntropy x - avg (n+2) g x) := by
  let m := (n:ℝ)+2
  have hder (x : ℝ) : HasDerivAt (avg (n+2) g) (m * avg (n+1) (diff g) x) x := by
    simpa [m,add_assoc, one_add_one_eq_two] using deriv (n+1) g x
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun x => m*(Real.log (1-x)-Real.log x) - m*avg (n+1) (diff g) x)
    (f'' := fun x => m*(-1/(1-x)-1/x) - m*(((n:ℝ)+1)*avg n (diff (diff g)) x))
  · exact (continuous_const.mul Real.binEntropy_continuous).continuousOn.sub
      (fun x _ => (hder x).continuousAt.continuousWithinAt)
  all_goals
    intro x hx
    rw [interior_Icc] at hx
    have hx0 := hx.1
    have hx1 := hx.2
    have hx' : 0 < 1-x := by linarith
  · exact (((Real.hasDerivAt_binEntropy hx0.ne' hx1.ne).const_mul m).sub
      (hder x)).hasDerivWithinAt
  · have d := hasDerivAt_id' x
    exact (((((d.const_sub 1).log hx'.ne').sub (d.log hx0.ne')).const_mul m).sub
      ((deriv n (diff g) x).const_mul m)).hasDerivWithinAt
  · have h := curvature n _ hx0.le hx1.le hg
    have he : avg n (fun i => -diff (diff g) i) x = -avg n (diff (diff g)) x := by
      have hh (f : ℕ → ℝ) (r : ℕ) : avg r (fun i => -f i) x = -avg r f x := by
        induction r generalizing f with
        | zero => rfl
        | succ r ih =>
          rw [avg, avg, ih, ih (fun i => f (i+1))]
          ring
      exact hh _ _
    rw [he] at h
    apply sub_nonpos.mpr
    apply mul_le_mul_of_nonneg_left _ (by dsimp [m]; positivity)
    field_simp
    linarith only [h]
#print axioms criterion
end
end Layer
