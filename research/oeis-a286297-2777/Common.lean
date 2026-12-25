import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace OMA.S_oeis_a286297

/-- The cell `(row, column)` of flattened index `i`. -/
def cell (i : ℕ) : ℕ × ℤ :=
  ((Nat.sqrt i), (i : ℤ) - (Nat.sqrt i : ℤ) ^ 2 - (Nat.sqrt i : ℤ))

/-- Two cells share a row, a column, or a diagonal of slope `+-1`. -/
def Conflict (p q : ℕ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.2 - p.1 = q.2 - q.1 ∨ p.2 + p.1 = q.2 + q.1

/-- The value placed at index `i` given the earlier filled cells `L`. -/
noncomputable def next (i : ℕ) (L : List ((ℕ × ℤ) × ℕ)) : ℕ :=
  sInf {v : ℕ | ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ v}

/-- The first `i` filled cells with their values, newest first. -/
noncomputable def fill : ℕ → List ((ℕ × ℤ) × ℕ)
  | 0 => []
  | i + 1 => (cell i, next i (fill i)) :: fill i

/-- A286297 at flattened index `i` (offset 0). -/
noncomputable def a (i : ℕ) : ℕ := next i (fill i)

/-- The entry of the triangle in row `r`, column `c` (meaningful for `|c| ≤ r`). -/
noncomputable def V (r : ℕ) (c : ℤ) : ℕ := a ((r : ℤ) ^ 2 + r + c).toNat

end OMA.S_oeis_a286297
namespace OMA.GreedyQueens

open OMA.S_oeis_a286297


theorem sqrt_flat {r s : ℕ} (h : s ≤ 2*r) : Nat.sqrt ((r*r+s : ℕ)) = r := by
  exact Nat.sqrt_add_eq r (by omega)

theorem cell_flat {r s : ℕ} (h : s ≤ 2*r) : cell ((r*r+s : ℕ)) = (r,(s:ℤ)-r) := by
  rw [cell, sqrt_flat h]
  simp only [ Nat.cast_add, Nat.cast_mul, Prod.mk.injEq, true_and]
  ring

theorem unflat (i : ℕ) : ∃ r s, s ≤ 2*r ∧ (r*r+s : ℕ)=i := by
  let r := Nat.sqrt i
  have h₁ : r*r ≤ i := Nat.sqrt_le _
  have h₂ : i < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  let s := i-r*r
  have hi : (r*r+s : ℕ)=i := by dsimp [s]; omega
  refine ⟨r,s,?_,hi⟩
  nlinarith

theorem fill_entries (n : ℕ) (e : (ℕ × ℤ) × ℕ) :
    e ∈ fill n ↔ ∃ i < n, e=(cell i,a i) := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    simp only [fill, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i,hi,he⟩)
      · exact ⟨n,by omega,he⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i=n
      · left; simpa [h,a] using he
      · exact Or.inr ⟨i,by omega,he⟩

theorem greedy_allowed (i : ℕ) :
    ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ a i := by
  classical
  change a i ∈ {v : ℕ | ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ v}
  apply Nat.sInf_mem
  let maximum := (fill i).toFinset.sup Prod.snd
  refine ⟨maximum+1,?_⟩
  intro e he _
  have h : e.2 ≤ maximum := Finset.le_sup (f:=Prod.snd) (List.mem_toFinset.mpr he)
  omega

theorem previous_blocks {i k : ℕ} (h : k < a i) :
    ∃ j < i, a j=k ∧ Conflict (cell i) (cell j) := by
  have hn : ¬ (∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ k) := by
    intro ha
    have hle : a i ≤ k := Nat.sInf_le ha
    omega
  push Not at hn
  obtain ⟨e,he,hc,hk⟩ := hn
  obtain ⟨j,hj,rfl⟩ := (fill_entries i e).mp he
  exact ⟨j,hj,hk,hc⟩

theorem flat_before {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (h : (t*t+u : ℕ) < (r*r+s : ℕ)) :
    t < r ∨ t=r ∧ u<s := by
  by_cases ht' : t=r
  · subst t
    right
    exact ⟨rfl,by omega⟩
  · left
    by_contra! hn
    have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

theorem flat_lt_of_row {r s t u : ℕ} (hr : s ≤ 2*r) (h : r<t) : (r*r+s : ℕ) < (t*t+u : ℕ) := by
  have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end OMA.GreedyQueens
