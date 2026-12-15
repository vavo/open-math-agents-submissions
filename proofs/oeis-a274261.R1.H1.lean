import OMAReductions.R_oeis_a274261_R1
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

-- Step oeis-a274261.R1.H1: hypothesis H1 of reduction oeis-a274261.R1
-- Credit: @vavo

open OMA.S_oeis_a274261

private def admissible (n k : ℕ) : Prop :=
  a135311 n < k ∧ ∀ p : ℕ, p.Prime →
    ∃ r : ZMod p, (∀ i : Fin (n + 1), (a135311 i.val : ZMod p) ≠ r) ∧ (k : ZMod p) ≠ r

private lemma large_prime (n k p : ℕ) (hp : p.Prime) (h : n + 2 < p) :
    ∃ r : ZMod p, (∀ i : Fin (n + 1), (a135311 i.val : ZMod p) ≠ r) ∧ (k : ZMod p) ≠ r := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let f : Option (Fin (n + 1)) → ZMod p
    | none => k
    | some i => a135311 i.val
  by_contra! hall
  have surj : Function.Surjective f := by
    intro r
    by_cases he : (k : ZMod p) = r
    · exact ⟨none, he⟩
    · have ht := mt (hall r) he
      push Not at ht
      obtain ⟨i, hi⟩ := ht
      exact ⟨some i, hi⟩
  have card := Fintype.card_le_of_surjective f surj
  rw [ZMod.card, Fintype.card_option, Fintype.card_fin] at card
  omega

private lemma extend (n : ℕ) (hprev : ∀ p : ℕ, p.Prime →
    ∃ r : ZMod p, ∀ i ≤ n, (a135311 i : ZMod p) ≠ r) :
    admissible n (a135311 (n+1)) := by
  have hex : {k | admissible n k}.Nonempty := by
    refine ⟨a135311 n + (n+2).factorial, Nat.lt_add_of_pos_right (Nat.factorial_pos _), ?_⟩
    intro p hp
    by_cases h : n + 2 < p
    · exact large_prime n _ p hp h
    obtain ⟨r, hr⟩ := hprev p hp
    refine ⟨r, fun i => hr i.val (by omega), ?_⟩
    have hz : ((n+2).factorial : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hp.pos (by omega))
    rw [Nat.cast_add, hz, add_zero]
    exact hr n le_rfl
  rw [a135311]
  exact Nat.sInf_mem hex

private lemma prefix_omits (n : ℕ) : ∀ p : ℕ, p.Prime →
    ∃ r : ZMod p, ∀ i ≤ n, (a135311 i : ZMod p) ≠ r := by
  induction n with
  | zero =>
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨1, ?_⟩
    intro i hi
    simp [show i = 0 by omega, a135311]
  | succ n ih =>
    intro p hp
    obtain ⟨r, hr, ht⟩ := (extend n ih).2 p hp
    refine ⟨r, ?_⟩
    intro i hi
    by_cases he : i = n+1
    · exact he.symm ▸ ht
    exact hr ⟨i, by omega⟩
-- uses note #2663308

theorem OMA.solution : OMA.R_oeis_a274261_R1.H1 := by
  classical
  intro p hp
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hall
  choose f hf using hall
  obtain ⟨r, hr⟩ := prefix_omits (Finset.univ.sup f) p hp
  exact hr (f r) (Finset.le_sup (f := f) (Finset.mem_univ r)) (hf r)
