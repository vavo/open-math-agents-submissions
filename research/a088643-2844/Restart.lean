import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Finset.Card

/-!
# A088643

Source: https://oeis.org/A088643
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Row `n ≥ 1` starts with `n`; the next term is always the largest `m` with `1 ≤ m < n` that has
not yet appeared in the row and such that `m` plus the previous term is prime; stop when no such
`m` exists. Conjecture (OEIS, verified for `n ≤ 400000`): row `n` is always a permutation of
`{1, …, n}`.

## Encoding

* `next n r` is the largest admissible `m` for the current row `r` (or `none`); the row is built
  by at most `n` steps (a row has at most `n` distinct entries), definition checked against the
  OEIS terms.
* Rows never repeat entries, so "permutation of `{1, …, n}`" is `(row n).toFinset = [1, n]`.
-/

namespace OMA.S_oeis_a088643

/-- The largest `m < n`, `m ≥ 1`, not in `r`, with `m + last r` prime. -/
def next (n : ℕ) (r : List ℕ) : Option ℕ :=
  ((List.range n).reverse.filter fun m =>
    decide (1 ≤ m ∧ m ∉ r ∧ (m + r.getLast!).Prime)).head?

/-- Extend the row `r` by at most `fuel` greedy steps. -/
def build (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, r => r
  | fuel + 1, r =>
    match next n r with
    | none => r
    | some m => build n fuel (r ++ [m])

/-- Row `n` of the triangle. -/
def row (n : ℕ) : List ℕ := build n n [n]

end OMA.S_oeis_a088643
-- Restart and maximality lemmas from the upstream A088643.R3 file.
namespace OMA.R_oeis_a088643_R3
open OMA.S_oeis_a088643 (row next build)

/-- Once a prefix has consumed the entire upper interval, future legal moves
depend only on the lower walk. -/
theorem next_after_upper {k n : ℕ} (hkn : k ≤ n) {p r : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n) (hk : k ∈ r) :
    next n (p ++ r) = next k r := by
  have hlast : (p ++ r).getLast! = r.getLast! := by
    simp [List.getLast?_eq_some_getLast (List.ne_nil_of_mem hk)]
  let good := fun x : ℕ => decide (1 ≤ x ∧ x ∉ p ++ r ∧ (x + r.getLast!).Prime)
  have hrange : List.range n = List.range k ++ (List.range (n-k)).map (k + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hkn]
  have hupper : (((List.range (n-k)).map (k + ·)).reverse.filter good) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    have used : k+i ∈ p ++ r := by
      rcases Nat.eq_zero_or_pos i with hz | hpos
      · simp [hz,hk]
      · exact List.mem_append_left _ ((hp _).mpr ⟨by omega, by omega⟩)
    simp only [good, used, not_true_eq_false, false_and, and_false, decide_false, Bool.false_eq_true, not_false_eq_true]
  unfold next
  rw [hlast]
  change ((List.range n).reverse.filter good).head? = _
  rw [hrange, List.reverse_append, List.filter_append, hupper, List.nil_append]
  apply congrArg List.head?
  apply List.filter_congr
  intro x hx
  have hlt := List.mem_range.mp (List.mem_reverse.mp hx)
  have hxp : x ∉ p := fun h => (Nat.not_lt_of_ge (Nat.le_of_lt hlt)) ((hp x).mp h).1
  simp [good,hxp]

theorem build_after_upper {k n : ℕ} (hkn : k ≤ n) {p : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n) (fuel : ℕ) (r : List ℕ) (hk : k ∈ r) :
    build n fuel (p ++ r) = p ++ build k fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ f ih =>
    simp only [build, next_after_upper hkn hp hk]
    cases h : next k r with
    | none => rfl
    | some x =>
      simpa only [List.append_assoc] using ih (r ++ [x]) (by simp [hk])

lemma build_of_stuck {n : ℕ} {r : List ℕ} (h : next n r = none) (fuel : ℕ) :
    build n fuel r = r := by
  cases fuel <;> simp [build,h]

lemma build_add (n a b : ℕ) (r : List ℕ) :
    build n (a+b) r = build n b (build n a r) := by
  induction a generalizing r with
  | zero => simp [build]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [build]
    cases h : next n r with
    | none => exact (build_of_stuck h b).symm
    | some x => exact ih (r ++ [x])

theorem row_restart {k n : ℕ} (hkn : k ≤ n) {p : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n)
    (hprefix : build n (n-k) [n] = p ++ [k]) :
    row n = p ++ row k := by
  unfold row
  calc
    build n n [n] = build n ((n-k)+k) [n] := by rw [Nat.sub_add_cancel hkn]
    _ = build n k (build n (n-k) [n]) := build_add _ _ _ _
    _ = p ++ build k k [k] := by
      rw [hprefix]
      exact build_after_upper hkn hp k [k] (by simp)


lemma next_of_largest {n y : ℕ} {r : List ℕ}
    (hy : 1 ≤ y) (hyn : y < n) (hu : y ∉ r) (hp : (y + r.getLast!).Prime)
    (hmax : ∀ z, y < z → z < n → (z + r.getLast!).Prime → z ∈ r) :
    next n r = some y := by
  let good := fun z : ℕ => decide (1 ≤ z ∧ z ∉ r ∧ (z+r.getLast!).Prime)
  have hrange : List.range n =
      List.range (y+1) ++ (List.range (n-(y+1))).map ((y+1) + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hyn]
  have discard : (((List.range (n-(y+1))).map ((y+1) + ·)).reverse.filter good) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hz
    obtain ⟨i,hi,rfl⟩ := hz
    simp only [good, decide_eq_true_eq]
    rintro ⟨_,hnot,hprime⟩
    exact hnot (hmax _ (by omega) (by omega) hprime)
  change ((List.range n).reverse.filter good).head? = some y
  rw [hrange, List.reverse_append, List.filter_append, discard, List.nil_append]
  simp [List.range_succ, good, hy, hu, hp, -List.getLast!_eq_getLast?_getD]

end OMA.R_oeis_a088643_R3
