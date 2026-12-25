import Record
import Mathlib.Data.Fintype.Card
namespace OMA.S_oeis_a396607

def Safe (a : ℕ → ℕ) (n : ℕ) (S : Set ℕ) : Prop :=
  let U : Set ℕ := {i | (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
    i = bitOffset a n ∨ i ∈ S}
  ∀ i ∈ U, ∀ j ∈ U, ¬ DiagonallyAdjacent (position i) (position j)

def window (s d w : ℕ) : Set ℕ := {i | s+d ≤ i ∧ i ≤ s+d+w}

lemma low_bits {e w x : ℕ} (hw : w ≤ e) (hx : x < 2^w) :
    bitLength (2^e+x) = e+1 ∧
    ∀ s i, OneAt s (2^e+x) i → i = s ∨ s+e+1 ≤ i+w ∧ i ≤ s+e := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have p := Nat.two_pow_pos e
  have nz : 2^e+x ≠ 0 := by omega
  have u : (2^e+x).log2 < e+1 := by
    rw [Nat.log2_lt nz,Nat.pow_succ];omega
  have l := (Nat.le_log2 nz).mpr (by omega : 2^e ≤ 2^e+x)
  have b : bitLength (2^e+x) = e+1 := by unfold bitLength;omega
  refine ⟨b,?_⟩
  rintro s i ⟨k,lim,eq,t⟩
  rw [b] at lim t
  by_cases z : k = 0
  · left;omega
  rw [Nat.testBit_two_pow_add_gt (by omega : e+1-1-k < e)] at t
  by_cases hi : w ≤ e+1-1-k
  · have sm := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt sm] at t
    contradiction
  right;omega

theorem skipped {a : ℕ → ℕ} {n d w : ℕ}
    (g : IsLeast {v | Eligible a n v} (a n)) (hd : 0 < d)
    (h : Safe a n (window (bitOffset a n) d w))
    (over : d+w < bitLength (a n)) :
    ∀ x < 2^w, ∃ j < n, a j = 2^(d+w-1)+x := by
  intro x hx
  by_contra hno
  let e := d+w-1
  obtain ⟨bl,bits⟩ := low_bits (by unfold e;omega : w ≤ e) hx
  have small : 2^e+x < a n := by
    have p : 0 < a n := g.1.1
    have q := Nat.two_pow_pos e
    have nz : 2^e+x ≠ 0 := by omega
    have f : (2^e+x).log2 < (a n).log2 := by
      unfold bitLength at bl over;omega
    exact Nat.lt_of_lt_of_le ((Nat.log2_lt nz).mp f)
      ((Nat.le_log2 (by omega : a n ≠ 0)).mp (Nat.le_refl _))
  apply Nat.not_le_of_lt small
  apply g.2
  refine ⟨Nat.add_pos_left (Nat.two_pow_pos _) _,fun j y z => hno ⟨j,y,z⟩,?_⟩
  have sub (i : ℕ) (hi : (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
      OneAt (bitOffset a n) (2^e+x) i ∨ i = bitOffset a n + bitLength (2^e+x)) :
      (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n ∨
        i ∈ window (bitOffset a n) d w := by
    rcases hi with f|f|f
    · exact .inl f
    · rcases bits _ _ f with r|r
      · exact .inr (.inl r)
      · exact .inr (.inr ⟨by unfold e at r;omega,by unfold e at r;omega⟩)
    · rw [bl] at f
      unfold e at f
      exact .inr (.inr ⟨by omega,by omega⟩)
  exact fun i hi j hj => h i (sub i hi) j (sub j hj)

theorem skip_cost {a : ℕ → ℕ} {n d w : ℕ}
    (g : IsLeast {v | Eligible a n v} (a n)) (hd : 0 < d)
    (h : Safe a n (window (bitOffset a n) d w))
    (over : d+w < bitLength (a n)) : 2^w ≤ n := by
  have all (x : Fin (2^w)) : ∃ j : Fin n, a j = 2^(d+w-1)+x.val := by
    obtain ⟨j,b,r⟩ := skipped g hd h over _ x.isLt
    exact ⟨⟨j,b⟩,r⟩
  choose f hf using all
  have inj : Function.Injective f := by
    intro x y e
    have eq := hf x
    rw [e,hf y] at eq
    exact Fin.ext (Nat.add_left_cancel eq.symm)
  simpa using Fintype.card_le_of_injective f inj

#print axioms skip_cost
end OMA.S_oeis_a396607
