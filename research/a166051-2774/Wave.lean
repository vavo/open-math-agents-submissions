import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Real
namespace Wave

noncomputable def g (x : ℝ) (n : ℕ) := (-1/2 : ℝ)^n * sin (2^n*x)
noncomputable def F (x : ℝ) := ∑' n, g x n

lemma major (x : ℝ) (n : ℕ) : ‖g x n‖ ≤ (1/2 : ℝ)^n := by
  rw [g,Real.norm_eq_abs,abs_mul,abs_pow,show |(-1/2 : ℝ)|=1/2 by norm_num]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

lemma geo : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma conv (x : ℝ) : Summable (g x) := Summable.of_norm_bounded geo (major x)

lemma bound (x : ℝ) : |F x| ≤ 2 := by
  have u : Summable (fun n => ‖g x n‖) := Summable.of_norm_bounded geo (fun n => by rw [norm_norm]; exact major x n)
  have h := (norm_tsum_le_tsum_norm u).trans
    (u.tsum_le_tsum (major x) geo)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num),Real.norm_eq_abs] at h
  norm_num at h
  exact h

lemma step (x : ℝ) : F x = sin x - F (2*x)/2 := by
  have h : (fun i : ℕ => g x (i+1)) = (fun i => (-1/2 : ℝ) * g (2*x) i) := by
    funext i
    simp only [g,pow_succ,mul_assoc]
    ring
  unfold F
  rw [(conv x).tsum_eq_zero_add,h,tsum_mul_left,show g x 0=sin x by simp [g]]
  ring

lemma refl (x : ℝ) : F (2*π-x) = -F x := by
  unfold F
  rw [← tsum_neg]
  apply tsum_congr
  intro n
  rw [g,g,show (2:ℝ)^n*(2*π-x) = -(2^n*x) + ((2^n : ℕ):ℝ)*(2*π) by push_cast;ring,
    Real.sin_add_nat_mul_two_pi,Real.sin_neg,mul_neg]

lemma fold (x : ℝ) : F x = sin x - sin (2*x) + F (π-2*x)/2 := by
  have h := step (π-2*x)
  rw [sin_pi_sub,show 2*(π-2*x)=2*π-2*(2*x) by ring,refl] at h
  linarith [step x,step (2*x)]

lemma up (x : ℝ) : F x = sin x * (1+cos (3*x)) + F (4*x-π)/4 := by
  have h := fold (π-2*x)
  rw [sin_pi_sub,show 2*(π-2*x)=2*π-4*x by ring,sin_two_pi_sub,
    show π-(2*π-4*x)=4*x-π by ring] at h
  have c := sin_sub_sin (4*x) (2*x)
  rw [show (4*x-2*x)/2=x by ring,show (4*x+2*x)/2=3*x by ring] at c
  linarith [fold x]

lemma nonneg (x : ℝ) (a : 0≤x) (b : x≤π) : 0≤F x := by
  have h (n : ℕ) (y : ℝ) (l : 0≤y) (r : y≤π) : -2*(1/2:ℝ)^n ≤ F y := by
    induction n generalizing y with
    | zero => simpa using (abs_le.mp (bound y)).1
    | succ n ih =>
      rw [pow_succ]
      have s := sin_nonneg_of_nonneg_of_le_pi l r
      have nn : 0≤(1/2:ℝ)^n := by positivity
      rcases le_total y (π/4) with small | mid
      · have t := mul_nonneg s (sub_nonneg.mpr (cos_le_one y))
        have e := step (2*y)
        rw [sin_two_mul,show 2*(2*y)=4*y by ring] at e
        linarith [step y,ih (4*y) (by linarith) (by linarith)]
      rcases le_total y (π/2) with m | big
      · have t := mul_nonneg s (show 0≤1+cos (3*y) by linarith [neg_one_le_cos (3*y)])
        linarith [up y,ih (4*y-π) (by linarith) (by linarith)]
      · linarith [step y,refl (2*y),ih (2*π-2*y) (by linarith) (by linarith)]
  by_contra! neg
  obtain ⟨n,v⟩ := exists_pow_lt_of_lt_one (show 0 < -F x/2 by linarith) (show (1/2:ℝ)<1 by norm_num)
  linarith [h n x a b]

#print axioms nonneg
end Wave
