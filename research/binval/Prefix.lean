import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Is BinVal the hardest linear function for the (1+1) EA? (Witt's question)

Source: C. Witt, Tight bounds on the optimization time of a randomized search heuristic on linear
functions, Combin. Probab. Comput. 22 (2013), https://doi.org/10.1017/S0963548312000600
Problem: https://lefttosolve.com/p/is-binval-the-hardest-linear-function-for-the-1-1-ea-witt-s-p-0039
Credit: @nlhoahiep

Question, as the source states it: "With the standard rate p=1/n, is the runtime on BinVal
stochastically largest among all linear functions, that is, Pr[T_{f_w}>t] ≤ Pr[T_BinVal>t] for all
n≥1, w∈(0,∞)^n, t≥0?" (The (1+1) EA: `x₀` uniform on `{0,1}^n`; in round `t` an offspring `y`
flips each bit of `x_t` independently with probability `p`; `x_{t+1} = y` if `f(y) ≥ f(x_t)`,
else `x_t`. `T_f = min {t ≥ 0 : f(x_t) = max f}`. `f_w(x) = ∑ w_i x_i`; BinVal has
`w_i = 2^{i-1}`.)

Conventions:
* Bit strings are `Fin n → Bool`; the bit `i : Fin n` stands for `x_{i+1}`, so BinVal has weight
  `2 ^ i` on bit `i`.
* The law of `x_t` is computed exactly: `law f p 0` is uniform, and
  `law f p (t+1) z = ∑_x law f p t x * ∑_y mutProb p x y * [the step from x with offspring y ends at z]`,
  with `mutProb p x y = ∏_i (p if x i ≠ y i else 1 - p)` the probability of the offspring `y`.
* The EA never accepts a worse point, so `f(x_s) ≤ f(x_t)` for `s ≤ t`; hence `T_f > t` iff
  `f(x_t) ≠ max f`. For positive weights the maximum is attained only at `1^n` (all `true`), so
  `Pr[T_{f_w} > t] = ∑_{z ≠ 1^n} law f_w p t z`. It suffices to take `t` a natural number
  (`Pr[T > t]` only depends on `⌊t⌋`).
* `p = 1/n`.

`main` states the positive answer. A counterexample (`n`, `w`, `t` violating the inequality) proves
its negation.
-/

/- Partial progress only. The one-step inequality in tail_of_switch is open. -/

namespace OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039

open BigOperators

/-- The probability that mutation with rate `p` turns `x` into `y`. -/
noncomputable def mutProb {n : ℕ} (p : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i, if x i = y i then 1 - p else p

/-- The law of `x_t` for the (1+1) EA with rate `p` maximising `f`. -/
noncomputable def law {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) : ℕ → (Fin n → Bool) → ℝ
  | 0 => fun _ => 1 / 2 ^ n
  | t + 1 => fun z =>
      ∑ x, law f p t x * ∑ y, mutProb p x y *
        (if f x ≤ f y then (if y = z then 1 else 0) else (if x = z then 1 else 0))

/-- `Pr[T_f > t]` for a function `f` whose maximum is attained only at `1^n`. -/
noncomputable def tail {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => true), law f p t z

/-- The linear function with weights `w`. -/
noncomputable def linear {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, if x i then w i else 0

/-- BinVal: weight `2 ^ i` on bit `i`. -/
noncomputable def binVal {n : ℕ} : (Fin n → Bool) → ℝ :=
  linear fun i => (2 : ℝ) ^ (i : ℕ)

variable {n : ℕ}
abbrev StringN (n : ℕ) := Fin n → Bool

def toggle (i : Fin n) (x : StringN n) : StringN n :=
  fun j => if j = i then !(x j) else x j

@[simp] lemma toggle_at (i : Fin n) (x : StringN n) : toggle i x i = !(x i) := by
  simp [toggle]

@[simp] lemma toggle_toggle (i : Fin n) (x : StringN n) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle,h]

lemma flip_sum (g : StringN n → ℝ) (i : Fin n) :
    ∑ y, g (toggle i y) = ∑ y, g y :=
  Equiv.sum_comp (⟨toggle i, toggle i, toggle_toggle i, toggle_toggle i⟩ :
    StringN n ≃ StringN n) g

lemma delta (w : Fin n → ℝ) (x : StringN n) (i : Fin n) :
    linear w (toggle i x) = linear w x + (if x i then -w i else w i) := by
  unfold linear
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => if x j then w j else 0) (Finset.mem_univ i)]
  have e : ∑ j ∈ Finset.univ.erase i, (if toggle i x j then w j else 0) =
      ∑ j ∈ Finset.univ.erase i, (if x j then w j else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [toggle,(Finset.mem_erase.mp hj).1]
  rw [e,toggle_at]
  cases x i <;> simp; ring

lemma mut_toggle (p : ℝ) (i : Fin n) (x y : StringN n) :
    mutProb p (toggle i x) (toggle i y) = mutProb p x y := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [toggle,hj]

lemma mut_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (x y : StringN n) :
    0 ≤ mutProb p x y := by
  apply Finset.prod_nonneg
  intro i _
  split <;> linarith

lemma mut_prefer {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (x y : StringN n) (i : Fin n)
    (h : x i = y i) : mutProb p (toggle i x) y ≤ mutProb p x y := by
  apply Finset.prod_le_prod
  · intro j _
    split <;> linarith
  · intro j _
    by_cases hj : j = i
    · subst j
      rw [toggle_at,h]
      cases y i <;> simp <;> linarith
    · simp [toggle,hj]

noncomputable def incoming (f : StringN n → ℝ) (p : ℝ) (μ : StringN n → ℝ)
    (z x : StringN n) : ℝ := if f x ≤ f z then μ x * mutProb p x z else 0

noncomputable def stay (f : StringN n → ℝ) (p : ℝ) (μ : StringN n → ℝ)
    (z y : StringN n) : ℝ := if f z ≤ f y then 0 else μ z * mutProb p z y

lemma split_law (f : StringN n → ℝ) (p : ℝ) (t : ℕ) (z : StringN n) :
    law f p (t+1) z = (∑ x, incoming f p (law f p t) z x) +
      ∑ y, stay f p (law f p t) z y := by
  rw [law]
  let a := incoming f p (law f p t)
  let r := stay f p (law f p t)
  calc
    _ = ∑ x, ∑ y, ((if y = z then a y x else 0) + if x = z then r x y else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases e : f x ≤ f y <;> simp [a,r,incoming,stay,e, mul_ite]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · simp [a]
      · rw [Finset.sum_comm]
        simp [r]

lemma law_nonneg (f : StringN n → ℝ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (t : ℕ)
    (z : StringN n) : 0 ≤ law f p t z := by
  induction t generalizing z with
  | zero => rw [law]; positivity
  | succ t ih =>
    rw [split_law]
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro x _
    · unfold incoming
      split
      · exact mul_nonneg (ih _) (mut_nonneg hp hq _ _)
      · exact le_rfl
    · unfold stay
      split
      · exact le_rfl
      · exact mul_nonneg (ih _) (mut_nonneg hp hq _ _)

def Rising (μ : StringN n → ℝ) : Prop :=
  ∀ i x, x i = false → μ x ≤ μ (toggle i x)

lemma incoming_pair {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2)
    {μ : StringN n → ℝ} (hm : ∀ x, 0 ≤ μ x) (hr : Rising μ)
    (i : Fin n) (z x : StringN n) (hz : z i = false) (hx : x i = false) :
    let a := incoming (linear w) p μ
    a z x + a z (toggle i x) ≤
      a (toggle i z) x + a (toggle i z) (toggle i x) := by
  dsimp only [incoming]
  have hdiag := mut_prefer hp hq x z i (hx.trans hz.symm)
  have hcross : mutProb p x (toggle i z) = mutProb p (toggle i x) z := by
    simpa using (mut_toggle p i (toggle i x) z)
  rw [mut_toggle, hcross, delta, delta]
  simp only [hx,hz,Bool.false_eq_true,if_false]
  have wi := hw i
  by_cases h : linear w x ≤ linear w z
  · rw [if_pos h, if_pos (show linear w x ≤ linear w z + w i by linarith),
      if_pos (show linear w x + w i ≤ linear w z + w i by linarith)]
    have hd := mul_nonneg (sub_nonneg.mpr (hr i x hx)) (sub_nonneg.mpr hdiag)
    have hb := mul_nonneg (hm (toggle i x)) (mut_nonneg hp hq (toggle i x) z)
    split <;> nlinarith only [hd,hb]
  · rw [if_neg h, if_neg (show ¬ linear w x + w i ≤ linear w z by linarith),
      if_neg (show ¬ linear w x + w i ≤ linear w z + w i by linarith)]
    simp only [add_zero]
    split
    · exact mul_nonneg (hm _) (mut_nonneg hp hq _ _)
    · exact le_rfl

lemma prefix_rising {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (t : ℕ) :
    Rising (law (linear w) p t) := by
  induction t with
  | zero => intro i x _; simp [law]
  | succ t ih =>
    intro i z hz
    have hm := law_nonneg (linear w) hp hq t
    rw [split_law,split_law]
    apply add_le_add
    · let a := incoming (linear w) p (law (linear w) p t)
      have h : ∑ x, (a z x + a z (toggle i x)) ≤
          ∑ x, (a (toggle i z) x + a (toggle i z) (toggle i x)) := by
        apply Finset.sum_le_sum
        intro x _
        cases hx : x i with
        | false => exact incoming_pair hw hp hq hm ih i z x hz hx
        | true =>
          have r := incoming_pair hw hp hq hm ih i z (toggle i x) hz (by simp [hx])
          dsimp only at r
          rw [toggle_toggle,add_comm,add_comm (incoming _ _ _ (toggle i z) (toggle i x))] at r
          exact r
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,flip_sum,flip_sum] at h
      unfold a at h
      linarith
    · rw [← flip_sum (stay (linear w) p _ (toggle i z)) i]
      apply Finset.sum_le_sum
      intro y _
      unfold stay
      rw [mut_toggle,delta,delta]
      simp only [hz,Bool.false_eq_true,if_false]
      have h0 := mut_nonneg hp hq z y
      have e := mul_le_mul_of_nonneg_right (ih i z hz) h0
      have d := mul_nonneg (hm (toggle i z)) h0
      have wi := hw i
      cases y i <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        split <;> split <;> first | assumption | exact le_rfl | linarith

noncomputable def step (f : StringN n → ℝ) (p : ℝ) (V : StringN n → ℝ)
    (x : StringN n) : ℝ := ∑ y, mutProb p x y * (if f x ≤ f y then V y else V x)

noncomputable def survive (f : StringN n → ℝ) (p : ℝ) : ℕ → StringN n → ℝ
  | 0 => fun x => if x ≠ fun _ => true then 1 else 0
  | r+1 => step f p (survive f p r)

lemma adjoint (f : StringN n → ℝ) (p : ℝ) (V : StringN n → ℝ) (t : ℕ) :
    ∑ z, law f p (t+1) z * V z = ∑ x, law f p t x * step f p V x := by
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [step,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : f x ≤ f y <;> simp [h,mul_ite,ite_mul,mul_assoc]

lemma survival_identity (f : StringN n → ℝ) (p : ℝ) (s r : ℕ) :
    tail f p (s+r) = ∑ z, law f p s z * survive f p r z := by
  induction r generalizing s with
  | zero => simp [tail,survive,Finset.sum_filter,mul_ite]
  | succ r ih =>
    rw [show s+r.succ = s+1+r from by omega, ih,adjoint,survive]

/-- It suffices to compare one step against a suffix of the competing objective
    for nonnegative measures increasing under each correction. -/
theorem tail_of_switch (f : StringN n → ℝ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2)
    (t : ℕ) (hs : ∀ (r : ℕ), r < t → ∀ μ : StringN n → ℝ, (∀ x, 0 ≤ μ x) →
      Rising μ → ∑ x, μ x * step f p (survive f p r) x ≤
        ∑ x, μ x * step binVal p (survive f p r) x) :
    tail f p t ≤ tail (binVal (n := n)) p t := by
  have hb (s : ℕ) : Rising (law (binVal (n := n)) p s) :=
    prefix_rising (fun i => by positivity) hp hq s
  have compare (s r : ℕ) (e : s+r = t) :
      tail f p t ≤ ∑ x, law binVal p s x * survive f p r x := by
    induction s generalizing r with
    | zero =>
      rw [← e, survival_identity]
      simp [law]
    | succ s ih =>
      rw [adjoint]
      apply le_trans (ih (r+1) (by omega))
      rw [survive]
      exact hs r (by omega) _ (law_nonneg _ hp hq _) (hb s)
  rw [show tail (binVal (n := n)) p t = _ from survival_identity binVal p t 0]
  simpa only [survive] using compare t 0 rfl

lemma tail_perm (w : Fin n → ℝ) (p : ℝ) (t : ℕ) (σ : Equiv.Perm (Fin n)) :
    tail (linear (w ∘ σ)) p t = tail (linear w) p t := by
  let e := σ.symm.arrowCongr (Equiv.refl Bool)
  have fit (x : StringN n) : linear (w ∘ σ) (e x) = linear w x :=
    Equiv.sum_comp σ (fun i => if x i then w i else 0)
  have mpEq (x y : StringN n) : mutProb p (e x) (e y) = mutProb p x y :=
    Equiv.prod_comp σ (fun i => if x i = y i then 1-p else p)
  have he : e (fun _ => true) = fun _ => true := rfl
  have h (r : ℕ) (x : StringN n) :
      survive (linear (w ∘ σ)) p r (e x) = survive (linear w) p r x := by
    induction r generalizing x with
    | zero =>
      simp only [survive]
      have hiff : e x ≠ (fun _ => true) ↔ x ≠ (fun _ => true) :=
        not_congr ⟨fun h => e.injective (h.trans he.symm), fun h => h ▸ he⟩
      simp only [hiff]
    | succ r ih =>
      rw [survive,survive]
      unfold step
      rw [← Equiv.sum_comp e]
      simp only [fit,mpEq,ih]
  rw [← zero_add t,survival_identity,survival_identity,← Equiv.sum_comp e]
  simp only [law,h]

lemma single_bit (w : Fin 1 → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) (p : ℝ) :
    tail (linear w) p t = tail (binVal (n := 1)) p t := by
  have c (x y : StringN 1) : linear w x ≤ linear w y ↔ binVal x ≤ binVal y := by
    have hw0 := hw 0
    simp only [binVal,linear,Fin.sum_univ_one,Fin.val_zero,pow_zero]
    cases x 0 <;> cases y 0 <;> simp [hw0.le,not_le.mpr hw0]
  have e (r : ℕ) : law (linear w) p r = law (binVal (n := 1)) p r := by
    induction r with
    | zero => rfl
    | succ r ih => funext z; simp only [law,ih,c]
  unfold tail
  rw [e]

def SwitchCondition : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ w : Fin d → ℝ, Monotone w → (∀ i, 0 < w i) →
    ∀ (r : ℕ) (μ : StringN d → ℝ), (∀ x, 0 ≤ μ x) → Rising μ →
    let V := survive (linear w) (1/d) r
    ∑ x, μ x * step (linear w) (1/d) V x ≤ ∑ x, μ x * step binVal (1/d) V x

theorem reduction (hs : SwitchCondition) :
    ∀ (n : ℕ) (w : Fin n → ℝ) (t : ℕ), 1 ≤ n → (∀ i, 0 < w i) →
      tail (linear w) (1 / n) t ≤ tail (binVal (n := n)) (1 / n) t := by
  intro d w t hd hw
  by_cases h : d = 1
  · subst d
    exact (single_bit w hw t _).le
  have hd2 : 2 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  rw [← tail_perm w _ t (Tuple.sort w)]
  apply tail_of_switch _ (by positivity) (one_div_le_one_div_of_le (by norm_num) hd')
  intro r _
  exact hs d hd2 _ (Tuple.monotone_sort w) (fun i => hw _) r

#print axioms prefix_rising
#print axioms reduction
end OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039
