import Orbit
import Mathlib.Data.Nat.Factorial.Basic

namespace OMA.S_mo_214358

variable {n m : ℕ} {op big : ℕ → ℕ → ℕ} (h : IsBadLaver n op)
include h

theorem bounded_hit {x : ℕ} (hx : 1 ≤ x) (xn : x < n) :
    ∃ p, 1 ≤ p ∧ p ≤ n-x ∧ op x p = n := by
  by_contra no
  have inc : ∀ j, 1 ≤ j → j ≤ n-x → x+j ≤ op x j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj jn
      by_cases z : j = 0
      · subst j
        rw [one h hx xn]
      have before := ih (by omega) (by omega)
      have le := (above h x hx xn j (by omega) (by omega)).2
      have lt : op x j < n := lt_of_le_of_ne le fun e => no ⟨j,by omega,by omega,e⟩
      have l := (above h (op x j) (by omega) lt (x+1) (by omega) (by omega)).1
      rw [next h hx xn (by omega) (by omega)]
      omega
  have lower := inc (n-x) (by omega) le_rfl
  have upper := (above h x hx xn (n-x) (by omega) (by omega)).2
  exact no ⟨n-x,by omega,le_rfl,by omega⟩

theorem shift_column {x p j : ℕ} (hx : 1 ≤ x) (xn : x < n)
    (hp : 1 ≤ p) (pn : p ≤ n) (top : op x p = n) (mult : p ∣ m)
    (hj : 1 ≤ j) (jn : m+j ≤ n) : op x (m+j) = op x j := by
  have loop : (walk op x)^[m] n = n := by
    obtain ⟨k,rfl⟩ := mult
    clear jn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Function.iterate_add_apply,entries h hx xn p hp pn,top,ih]
  rw [← entries h hx xn (m+j) (by omega) jn, Nat.add_comm m j,
      Function.iterate_add_apply,loop, entries h hx xn j hj (by omega)]

variable (H : IsBadLaver (m+n) big)
include H

theorem tail_copy (a : ℕ)
    (periods : ∀ u, a < u → u < n → ∃ p, 1 ≤ p ∧ p ≤ n ∧ op u p = n ∧ p ∣ m)
    (x : ℕ) (ax : a ≤ x) (hx : 1 ≤ x) (xn : x < n) :
    ∀ j, 1 ≤ j → j ≤ n → big (m+x) j = m + op x j := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro _ jn
    by_cases z : j = 0
    · subst j
      rw [one H (by omega) (by omega),one h hx xn]
      omega
    rw [next H (by omega) (by omega) (by omega) (by omega), ih (by omega) (by omega),
        next h hx xn (by omega) (by omega)]
    obtain ⟨lo,hi⟩ := above h x hx xn j (by omega) (by omega)
    by_cases e : op x j = n
    · rw [e,H.1 _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),
          h.1 _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
      omega
    have recu := tail_copy a periods (op x j) (by omega) (by omega) (by omega)
    obtain ⟨p,hp,pn,top,d⟩ := periods (op x j) (by omega) (by omega)
    have hit : big (m+op x j) p = m+n := by rw [recu p hp pn,top]
    rw [Nat.add_assoc m x,shift_column H (by omega) (by omega) hp (by omega) hit d
      (by omega) (by omega),recu (x+1) (by omega) (by omega)]
termination_by n-x
decreasing_by omega

theorem copy_factorial {a x : ℕ} (ax : a ≤ x) (hx : 1 ≤ x) (xn : x < n)
    (d : (n-a).factorial ∣ m) :
    ∀ j, 1 ≤ j → j ≤ n → big (m+x) j = m + op x j := by
  refine tail_copy h H a ?_ x ax hx xn
  intro u au un
  obtain ⟨p,hp,le,e⟩ := bounded_hit h (by omega : 1 ≤ u) un
  exact ⟨p,hp,by omega,e,(Nat.dvd_factorial hp (by omega : p ≤ n-a)).trans d⟩

#print axioms copy_factorial
end OMA.S_mo_214358
