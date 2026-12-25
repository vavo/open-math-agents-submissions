import Lift
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Pigeonhole
open Nat
namespace Cute

lemma increment {m c z : ℕ} {A : ℕ → Prop} (hm : 0 < m) (hc : m.Coprime 7)
    (h₀ : A c) (h₁ : A (c+1)) (hd : c+1 < 7) (hz : Good A z) :
    ∃ w, Good A w ∧ z < w ∧ w ≡ z+1 [MOD m] := by
  let f (x : ℕ) := c+7*x
  have cancel (i x y : ℕ) (h : f^[i] x ≡ f^[i] y [MOD m]) : x ≡ y [MOD m] := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih (ModEq.cancel_left_of_coprime hc (ModEq.add_left_cancel' c h))
  let g (i : ℕ) : Fin m := ⟨f^[i] z % m, mod_lt _ hm⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite g
  obtain ⟨l,k,he'⟩ : ∃ l k, g (l+(k+1)) = g l := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i,j-i-1, by rw [show i+(j-i-1+1) = j by omega, he]⟩
    · exact ⟨j,i-j-1, by rw [show j+(i-j-1+1) = i by omega, he]⟩
  have hh : f^[l+(k+1)] z ≡ f^[l] z [MOD m] := congrArg Fin.val he'
  rw [Function.iterate_add_apply] at hh
  have eq := cancel l _ _ hh
  rw [Function.iterate_succ_apply'] at eq
  have aux (j : ℕ) : Good A (f^[j] z) ∧ z ≤ f^[j] z := by
    induction j with
    | zero => exact ⟨hz,le_rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨prepend h₀ (by omega) ih.1,by change z ≤ c+7*f^[j] z; omega⟩
  refine ⟨_,prepend h₁ hd (aux k).1,?_,?_⟩
  · have := (aux k).2; omega
  · rw [show c+1+7*f^[k] z = f (f^[k] z)+1 by unfold f; omega]
    exact eq.add_right 1

lemma chooseHigh {m c : ℕ} {A : ℕ → Prop} (hm : 0 < m) (hc : m.Coprime 7)
    (h₀ : A c) (h₁ : A (c+1)) (hd : c+1 < 7) (k x r N : ℕ) :
    ∃ z, Good A z ∧ N < x+7^k*z ∧ x+7^k*z ≡ r [MOD m] := by
  have iter (t : ℕ) : ∃ w, Good A w ∧ t ≤ w ∧ w ≡ t [MOD m] := by
    induction t with
    | zero => exact ⟨0,by simp [Good],le_rfl,ModEq.rfl⟩
    | succ t ih =>
      obtain ⟨w,hw,ht,he⟩ := ih
      obtain ⟨v,hv,hwv,he'⟩ := increment hm hc h₀ h₁ hd hw
      exact ⟨v,hv,by omega,he'.trans (he.add_right 1)⟩
  obtain ⟨d,hd'⟩ : ∃ d, 7^k*d ≡ 1 [MOD m] := by
    by_cases h : m = 1
    · exact ⟨0, by rw [h]; simp [ModEq]⟩
    obtain ⟨d,_,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hc.symm.pow_left k) (by omega)
    exact ⟨d, by rw [ModEq,he,Nat.mod_eq_of_lt (show 1<m by omega)]⟩
  let u := m*x+r-x
  obtain ⟨w,hw,ht,he⟩ := iter (m*(N+1)+d*u)
  refine ⟨w,hw,?_,?_⟩
  · have h1 := Nat.le_mul_of_pos_left (N+1) hm
    have h2 := Nat.le_mul_of_pos_left w (show 0<7^k by positivity)
    omega
  · have hp : 7^k*w ≡ 1*u [MOD m] := by
      apply ((he.trans ModEq.modulus_mul_add).mul_left (7^k)).trans
      rw [← mul_assoc]
      exact hd'.mul_right u
    apply (hp.add_left x).trans
    rw [one_mul, show x+u=m*x+r by have := Nat.le_mul_of_pos_left x hm; unfold u; omega]
    exact ModEq.modulus_mul_add

open OMA.S_mo_504280 in
theorem arbitrary (M n N : ℕ) (hM : 0 < M) :
    ∃ v, IsCute 7 v ∧ N < v ∧ v ≡ n [MOD M] := by
  obtain ⟨k,m,h7,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' 7 (by decide)
  have hc := (Nat.Prime.coprime_iff_not_dvd (show Nat.Prime 7 by decide)).mpr h7
  have hm' : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at h7)
  obtain ⟨x,y,hx,hy,hp⟩ := low k n
  obtain ⟨s,hs,hs',hs''⟩ := chooseHigh (c:=0) (A:=X) hm' hc.symm
    (by decide) (by decide) (by decide) k x 1 (N+1)
  obtain ⟨t,ht,ht',ht''⟩ := chooseHigh (c:=2) (A:=Y) hm' hc.symm
    (by decide) (by decide) (by decide) k y n 1
  refine ⟨(x+7^k*s)*(y+7^k*t),⟨_,_,by exact lt_of_le_of_lt (Nat.le_add_left 1 N) hs',
    ht',rfl,List.disjoint_left.mpr ?_⟩,lt_of_lt_of_le (lt_trans (by omega) hs')
      (Nat.le_mul_of_pos_right _ (by omega)),?_⟩
  · intro a ha hb
    have h1 := hx _ hs a ha
    have h2 := hy _ ht a hb
    unfold X at h1
    unfold Y at h2
    omega
  · rw [hm, ← Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_left k)]
    constructor
    · rw [add_comm x, add_comm y]
      exact (ModEq.modulus_mul_add.mul ModEq.modulus_mul_add).trans hp
    · simpa using hs''.mul ht''
#print axioms arbitrary
end Cute
