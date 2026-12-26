import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ByContra
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A369825: direct prime entry when the radical quotient is one

Source: https://oeis.org/A369825, comment (i).
Michael De Vlieger's notes: https://oeis.org/A369825/a369825.txt, §4(i).
OEIS text and data: OEIS Foundation, CC BY-SA 4.0.
Credit: @AlfredMelson

The source uses one-based indices and the initial terms `a(1) = 1`, `a(2) = 2`.
At step `n ≥ 3`, divide the radical of the product of all previous terms by
the radical of `a(n-2)`; choose the least positive unused multiple of that quotient.
`history n` contains exactly the first `n` terms. The value `a 0 = 0` is only
an indexing convention and never occurs in a history or the conjecture's range.

The minimization is nonempty on every reachable history: all its terms are positive,
its second-last term divides its product, and hence the denominator radical divides
the numerator radical. The quotient `w` is therefore positive, and
`w * (history.sum + 1)` is a positive multiple larger than every term in the history.

The conjecture includes both assertions in source comment (i): the next term is the
least prime absent from the history, and no previous term is divisible by that prime.
It does not assert that this case occurs again after the examples producing 3, 5, 7.
-/

namespace OMA.S_oeis_a369825

open UniqueFactorizationMonoid

/-- The source's `rad(r(n)) / rad(a(n-2))`, for the list of previous terms. -/
noncomputable def quotient (l : List ℕ) : ℕ :=
  radical l.prod / radical (l[l.length - 2]!)

/-- The least positive multiple of the quotient not already in the history. -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l}

/-- The first `n` terms, with the two prescribed seeds followed by the greedy rule. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let l := history n
    l ++ [if n = 0 then 1 else if n = 1 then 2 else nextTerm l]

/-- The one-based sequence; the index-zero value is unused. -/
noncomputable def a (n : ℕ) : ℕ := (history n).getLastD 0

end OMA.S_oeis_a369825
namespace OMA.PrimeEntrance

open UniqueFactorizationMonoid OMA.S_oeis_a369825

theorem member_dvd_product {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hl) _

theorem member_le_sum {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · simp
    · simpa using le_trans (ih hl) (Nat.le_add_left l.sum b)

theorem next_spec (l : List ℕ) (hq : 0 < quotient l) :
    IsLeast {m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l} (nextTerm l) := by
  let q := quotient l
  have hx : l.sum < q * (l.sum + 1) := by
    change 0 < q at hq
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa using Nat.mul_le_mul_right (l.sum+1) hq)
  have ex : ({m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l} : Set ℕ).Nonempty :=
    ⟨q * (l.sum + 1), by omega, dvd_mul_right _ _, fun hm => (Nat.not_le_of_lt hx) (member_le_sum hm)⟩
  exact ⟨Nat.sInf_mem ex, fun _ hm => Nat.sInf_le hm⟩

theorem quotient_properties (l : List ℕ) (hl : 2 ≤ l.length) (hprod : l.prod ≠ 0) :
    0 < quotient l ∧ quotient l ∣ radical l.prod := by
  have hi : l.length - 2 < l.length := by omega
  have hm : l[l.length - 2]! ∈ l := by
    rw [getElem!_pos l _ hi]
    exact List.getElem_mem hi
  have hd := radical_dvd_radical (member_dvd_product hm) hprod
  obtain ⟨c, hc⟩ := hd
  have hp := Nat.radical_pos l[l.length - 2]!
  have hpos := Nat.radical_pos l.prod
  have hn : 0 < c := by by_contra! hz; simp_all
  unfold quotient
  rw [hc, Nat.mul_div_cancel_left _ hp]
  exact ⟨hn, dvd_mul_left _ _⟩

end OMA.PrimeEntrance

namespace OMA.PrimeEntrance

open UniqueFactorizationMonoid OMA.S_oeis_a369825

theorem history_length (n : ℕ) : (history n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

theorem history_next (n : ℕ) (hn : 2 ≤ n) :
    history (n+1) = history n ++ [nextTerm (history n)] := by
  simp [history, show n ≠ 0 by omega, show n ≠ 1 by omega]

theorem history_regular (n : ℕ) : (history n).prod ≠ 0 ∧ (history n).Nodup := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rcases n with _ | n
    · simp [history]
    rcases n with _ | n
    · simp [history]
    have hl : 2 ≤ (history (n+2)).length := by rw [history_length]; omega
    have hq := (quotient_properties _ hl ih.1).1
    obtain ⟨⟨ht, _, hnew⟩, _⟩ := next_spec _ hq
    rw [history_next _ (by omega)]
    exact ⟨by simpa [List.prod_append] using mul_ne_zero ih.1 (Nat.ne_of_gt ht),
      by
        simp [List.nodup_append]
        exact ⟨ih.2, fun _ ha e => hnew (e ▸ ha)⟩⟩

end OMA.PrimeEntrance
namespace OMA.PrimeEntrance

open UniqueFactorizationMonoid OMA.S_oeis_a369825

theorem history_snoc (n : ℕ) : history (n+1) = history n ++ [a (n+1)] := by
  simp [a, history]

theorem lookup_entry (n i : ℕ) (h : i < n) : (history n)[i]! = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hi : i < (history n ++ [a (n+1)]).length := by simp [history_length]; omega
    rw [history_snoc n, getElem!_pos (history n ++ [a (n+1)]) i hi]
    by_cases hlt : i < n
    · have hin : i < (history n).length := by simpa [history_length] using hlt
      rw [List.getElem_append_left hin]
      simpa [getElem!_pos (history n) i hin] using ih hlt
    · have : i = n := by omega
      subst i
      simp [List.getElem_append_right, history_length]

theorem entry_mem {n j : ℕ} (hj : 0 < j) (hn : j ≤ n) : a j ∈ history n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hi : j < n := by omega
  have hl : j < (history n).length := by simpa [history_length] using hi
  rw [← lookup_entry n j hi, getElem!_pos (history n) j hl]
  exact List.getElem_mem hl
end OMA.PrimeEntrance
