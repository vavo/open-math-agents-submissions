import Ages
import Mathlib.Tactic.Positivity

namespace Skyline

def Recent (x : ℕ → ℕ) (j g W : ℕ) := j ≤ W ∨ ∃ p, p < j ∧ j-p ≤ W ∧ x j ≤ x p + g

lemma radius (x : ℕ → ℕ) {i j g W : ℕ} (hg : 0 < g)
    (level : 2*g ≤ x j) (down : x j ≤ x i)
    (vis : Sees x i j (x j - 2*g)) (near : Recent x j g W) :
    (j-i)*g ≤ W*x i := by
  by_cases short : j-i ≤ W
  · exact Nat.mul_le_mul short (by omega)
  obtain ⟨p,pj,pw,px⟩ := near.resolve_left (by omega)
  have ip : i < p := by omega
  have E := vis.2 p ip pj
  have cut : (j-i)*(x j-g) ≤ (j-p)*x i + (p-i)*(x j-2*g) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) E
  have d : j-i = j-p+(p-i) := by omega
  have f : x j-g = x j-2*g+g := by omega
  rw [f, Nat.mul_add] at cut
  have u := Nat.mul_le_mul_right (x j-2*g) (show p-i ≤ j-i by omega)
  have v := Nat.mul_le_mul_right (x i) pw
  omega

lemma bands (x : ℕ → ℕ) (i g D m : ℕ) (hd : 0 < D)
    (T : Finset ℕ) (ok : ∀ j ∈ T, 2*g ≤ x j ∧ x j ≤ x i ∧
      Sees x i j (x j - 2*g) ∧ j-i < D*2^m) :
    T.card*g ≤ D*g + m*x i := by
  induction m generalizing T with
  | zero =>
    have sub : T ⊆ Finset.Ioc i (i+D) := by
      intro j hj
      obtain ⟨_,_,v,d⟩ := ok j hj
      simp only [pow_zero, mul_one] at d
      exact Finset.mem_Ioc.mpr ⟨v.1, by omega⟩
    have b := Finset.card_le_card sub
    rw [Nat.card_Ioc] at b
    simp only [Nat.add_sub_cancel_left] at b
    simpa using Nat.mul_le_mul_right g b
  | succ m ih =>
    let A := T.filter fun j => j-i < D*2^m
    let B := T.filter fun j => ¬ j-i < D*2^m
    have a := ih A fun j hj => by
      obtain ⟨h,small⟩ := Finset.mem_filter.mp hj
      exact ⟨(ok j h).1,(ok j h).2.1,(ok j h).2.2.1,small⟩
    have b := shell x i (D*2^m) (2*g) (by positivity) B fun j hj => by
      obtain ⟨h,big⟩ := Finset.mem_filter.mp hj
      obtain ⟨u,v,w,d⟩ := ok j h
      rw [pow_succ, ← mul_assoc, mul_comm _ 2] at d
      exact ⟨le_of_not_gt big,d,u,v,w⟩
    have eq : A.card+B.card=T.card := Finset.card_filter_add_card_filter_not (s := T) (fun j => j-i < D*2^m)
    rw [← eq,Nat.add_mul,Nat.succ_mul]
    nlinarith only [a,b]

theorem downward (x : ℕ → ℕ) {i g W m : ℕ} (hg : 0 < g)
    (hW : W ≤ 2^m) (T : Finset ℕ)
    (ok : ∀ j ∈ T, 2*g ≤ x j ∧ x j ≤ x i ∧
      Sees x i j (x j - 2*g) ∧ Recent x j g W) :
    T.card*g ≤ (m+2)*x i := by
  by_cases ne : T.Nonempty
  · obtain ⟨j,hj⟩ := ne
    have a := (ok j hj).1
    have b := (ok j hj).2.1
    let D := x i / g + 1
    have B := Nat.div_mul_le_self (x i) g
    have C : x i < D*g := by
      exact (Nat.div_lt_iff_lt_mul hg).mp (by exact Nat.lt_succ_self _)
    have L := bands x i g D m (Nat.succ_pos _) T fun j hj => by
      obtain ⟨l,d,v,n⟩ := ok j hj
      refine ⟨l,d,v, Nat.lt_of_mul_lt_mul_right (a := g) ?_⟩
      have R := radius x hg l d v n
      calc
        (j-i)*g ≤ W*x i := R
        _ ≤ 2^m*x i := Nat.mul_le_mul_right _ hW
        _ < 2^m*(D*g) := Nat.mul_lt_mul_of_pos_left C (by positivity)
        _ = D*2^m*g := by ring
    dsimp [D] at L
    nlinarith only [L,B,a,b]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

#print axioms downward
end Skyline
