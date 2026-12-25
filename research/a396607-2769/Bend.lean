import Hole
namespace OMA.S_oeis_a396607

def insertZero (b x : ℕ) := x+2^b*(x/2^b)

lemma insert_props (b x w : ℕ) (hx : x < 2^w) :
    insertZero b x < 2^(w+1) ∧ (insertZero b x).testBit b = false := by
  unfold insertZero
  constructor
  · have := Nat.div_add_mod x (2^b)
    rw [Nat.pow_succ]
    omega
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    simp;omega

lemma insert_inj (b : ℕ) : Function.Injective (insertZero b) := by
  intro x y eq
  have inc (i j : ℕ) (lt : i < j) : insertZero b i < insertZero b j :=
    Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_left _ (Nat.div_le_div_right lt.le))
  by_cases h : x < y
  · exact False.elim ((inc x y h).ne eq)
  by_cases l : y < x
  · exact False.elim ((inc y x l).ne eq.symm)
  omega

theorem bend_cost {a : ℕ → ℕ} {n d w q : ℕ}
    (g : IsLeast {v | Eligible a n v} (a n)) (hd : 0 < d) (qb : q < d+w+1)
    (h : Safe a n {i | i ∈ window (bitOffset a n) d (w+1) ∧ i ≠ bitOffset a n + q})
    (over : d+w+1 < bitLength (a n)) : 2^w ≤ n := by
  let e := d+w
  let b := e-q
  have all (x : Fin (2^w)) : ∃ j : Fin n, a j = 2^e+insertZero b x := by
    by_contra old
    obtain ⟨hx,z⟩ := insert_props b x w x.isLt
    obtain ⟨bl,bits⟩ := low_bits (by unfold e;omega : w+1 ≤ e) hx
    have small : 2^e+insertZero b x < a n := by
      have p : 0 < a n := g.1.1
      have t := Nat.two_pow_pos e
      have nz : 2^e+insertZero b x ≠ 0 := by omega
      have f : (2^e+insertZero b x).log2 < (a n).log2 := by
        unfold bitLength at bl over;omega
      exact Nat.lt_of_lt_of_le ((Nat.log2_lt nz).mp f)
        ((Nat.le_log2 (by omega : a n ≠ 0)).mp (Nat.le_refl _))
    apply Nat.not_le_of_lt small
    apply g.2
    refine ⟨Nat.add_pos_left (Nat.two_pow_pos _) _,fun j y z' => old ⟨⟨j,y⟩,z'⟩,?_⟩
    have sub (i : ℕ) (hi : (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        OneAt (bitOffset a n) (2^e+insertZero b x) i ∨
          i = bitOffset a n + bitLength (2^e+insertZero b x)) :
        (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n ∨
          i ∈ window (bitOffset a n) d (w+1) ∧ i ≠ bitOffset a n + q := by
      rcases hi with f|f|f
      · exact .inl f
      · rcases bits _ _ f with r|r
        · exact .inr (.inl r)
        · refine .inr (.inr ⟨⟨by unfold e at r;omega,by unfold e at r;omega⟩,?_⟩)
          intro eq
          obtain ⟨k,hk,iok,one⟩ := f
          rw [bl, Nat.testBit_two_pow_add_gt (by omega : e+1-1-k < e),
            show e+1-1-k = b by unfold b;omega,z] at one
          contradiction
      · rw [bl] at f
        unfold e at f
        exact .inr (.inr ⟨⟨by omega,by omega⟩,by omega⟩)
    exact fun i hi j hj => h i (sub i hi) j (sub j hj)
  choose f hf using all
  have inj : Function.Injective f := by
    intro x y hxy
    have eq := hf x
    rw [hxy,hf y] at eq
    exact Fin.ext (insert_inj b (Nat.add_left_cancel eq.symm))
  simpa using Fintype.card_le_of_injective f inj

#print axioms bend_cost
end OMA.S_oeis_a396607
