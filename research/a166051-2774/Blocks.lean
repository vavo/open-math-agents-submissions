import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace Blocks
open Finset
abbrev C (m n : ℕ) := jacobiSym (n : ℤ) m
abbrev P (m n : ℕ) := ∑ i ∈ Icc 1 n, C m i
-- Prefix increment as in A166051.R2.
lemma sum_next (k u : ℕ) : P k (u+1) = P k u + C k (u+1) := by
  have eq : Icc 1 (u+1) = insert (u+1) (Icc 1 u) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  unfold P
  rw [eq,sum_insert (by simp), add_comm]
lemma zero (m : ℕ) : P m 0=0 := by simp [P]
lemma reflect {m : ℕ} (h : m%4=3) (i : ℕ) (hi : i≤m) :
    C m (m-i) = - C m i := by
  have e : (↑(m-i) : ℤ) % (m : ℤ) = (-(i : ℤ)) % (m : ℤ) := by
    rw [Nat.cast_sub hi, sub_eq_neg_add, Int.add_emod_right]
  rw [C,C,jacobiSym.mod_left' e,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four h,neg_one_mul]

lemma mirror {b : ℕ} (h : b%4=1) (i : ℕ) (hi : i≤6*b) :
    P (6*b+1) (6*b-i) = P (6*b+1) i := by
  suffices ∀ t≤6*b, P (6*b+1) (6*b-t) - P (6*b+1) t = P (6*b+1) (6*b) by
    have := this (3*b) (by omega)
    rw [show 6*b-3*b=3*b by omega] at this
    have v := ‹∀ t≤6*b, _› i hi
    omega
  intro t
  induction t with
  | zero => simp [zero]
  | succ t ih =>
    intro ht
    specialize ih (by omega)
    have a := sum_next (6*b+1) (6*b-(t+1))
    rw [show 6*b-(t+1)+1=6*b-t by omega] at a
    have d := reflect (show (6*b+1)%4=3 by omega) (t+1) (by omega)
    rw [show 6*b+1-(t+1)=6*b-t by omega] at d
    rw [sum_next _ t]
    omega

lemma j3 {b : ℕ} (h : b%4=1) : jacobiSym 3 (6*b+1) = -1 := by
  have f := jacobiSym.quadratic_reciprocity_three_mod_four (show 3%4=3 by decide)
      (show (6*b+1)%4=3 by omega)
  have e : (↑(6*b+1) : ℤ) % ((3:ℕ):ℤ) = (1:ℤ)%((3:ℕ):ℤ) := by omega
  rw [jacobiSym.mod_left' e,jacobiSym.one_left] at f
  exact f

lemma shift {b : ℕ} (h : b%4=1) (i j t : ℕ) (v : 3*j=i+t*(6*b+1)) :
    C (6*b+1) i = -C (6*b+1) j := by
  have e : (↑(3*j) : ℤ) % (↑(6*b+1) : ℤ) = (i : ℤ) % (↑(6*b+1) : ℤ) := by
    rw [v,Nat.cast_add,Nat.cast_mul,Int.add_mul_emod_self_right]
  rw [C,C,← jacobiSym.mod_left' e,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,j3 h,neg_one_mul]

lemma block {b : ℕ} (h : b%4=1) (t : ℕ) :
    let m := 6*b+1
    C (3*m) (3*t+1) = -C m (4*b+t+1) ∧ C (3*m) (3*t+2) = C m (2*b+t+1) ∧ C (3*m) (3*t+3) = 0 := by
  dsimp only
  have s (i : ℕ) : C (3*(6*b+1)) i = jacobiSym ((i:ℤ)%3) 3 * C (6*b+1) i := by
    unfold C
    rw [jacobiSym.mul_right' _ (by decide : 3≠0) (show 6*b+1≠0 by omega),jacobiSym.mod_left _ 3]
    rfl
  rw [s,s,s,show (↑(3*t+1) : ℤ)%3=1 by omega,show (↑(3*t+2) : ℤ)%3=2 by omega,
    show (↑(3*t+3) : ℤ)%3=0 by omega,jacobiSym.one_left,
    jacobiSym.at_two (by decide : Odd 3),ZMod.χ₈_nat_eq_if_mod_eight,jacobiSym.zero_left (by decide : 1<3),
    shift h (3*t+1) (4*b+t+1) 2 (by omega),shift h (3*t+2) (2*b+t+1) 1 (by omega)]
  norm_num

lemma full {b : ℕ} (h : b%4=1) (t : ℕ) :
    let m := 6*b+1
    P (3*m) (3*t)=P m (2*b+t) - P m (4*b+t) := by
  dsimp only
  induction t with
  | zero =>
    have v := mirror h (2*b) (by omega)
    rw [show 6*b-2*b=4*b by omega] at v
    simp only [mul_zero,zero,add_zero,v,sub_self]
  | succ t ih =>
    obtain ⟨a,c,d⟩ := block h t
    rw [show 3*(t+1)=3*t+2+1 by omega,sum_next,sum_next _ (3*t+1),sum_next _ (3*t),
      ← add_assoc (2*b),← add_assoc (4*b),sum_next _ (2*b+t),sum_next _ (4*b+t)]
    rw [a,c,d,ih];ring

lemma part {b : ℕ} (h : b%4=1) (t : ℕ) :
    let m := 6*b+1
    P (3*m) (3*t+1)=P m (2*b+t) - P m (4*b+t+1) := by
  dsimp only
  rw [sum_next,full h,(block h t).1,sum_next _ (4*b+t)]
  omega

#print axioms full
#print axioms part
end Blocks
