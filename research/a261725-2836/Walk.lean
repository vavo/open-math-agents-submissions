import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity
namespace OMA.S_oeis_a261725

/-- `x` and `y` differ by a power of 10 with no carry. -/
def Adj (x y : ℕ) : Prop :=
  ∃ k : ℕ, (y = x + 10 ^ k ∧ (x / 10 ^ k) % 10 ≠ 9) ∨ (x = y + 10 ^ k ∧ (y / 10 ^ k) % 10 ≠ 9)

/-- The least unused number adjacent to the newest term of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {y : ℕ | y ∉ L ∧ Adj (L.headD 0) y}

/-- `terms k = [a(k), ..., a(0)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A261725(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

end OMA.S_oeis_a261725
-- history through parent from the desk note of manolosake, 12 December 2026 05:01 UTC.
open OMA.S_oeis_a261725
namespace DecimalWalk

lemma history (x t : ℕ) : x ∈ terms t ↔ ∃ j ≤ t, a j = x := by
  induction t with
  | zero => simp [terms, a, eq_comm]
  | succ t ih =>
    rw [terms, List.mem_cons, ih]
    change x = a (t+1) ∨ _ ↔ _
    constructor
    · rintro (h | ⟨j,hj,e⟩)
      · exact ⟨t+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, e⟩
    · rintro ⟨j,hj,e⟩
      by_cases h : j = t+1
      · subst j; exact Or.inl e.symm
      · exact Or.inr ⟨j, by omega, e⟩

lemma choice (t : ℕ) :
    IsLeast {y : ℕ | y ∉ terms t ∧ Adj (a t) y} (a (t+1)) := by
  have ht : a (t+1) = OMA.S_oeis_a261725.next (terms t) := by
    simp only [a, terms, List.headD_cons]
  rw [ht]
  suffices h : {y : ℕ | y ∉ terms t ∧ Adj (a t) y}.Nonempty from
    ⟨Nat.sInf_mem h, fun _ hy => Nat.sInf_le hy⟩
  let m := (terms t).toFinset.sup id + a t
  let k := Nat.log 10 m + 1
  have hk : m < 10 ^ k := Nat.lt_pow_succ_log_self (by decide) m
  refine ⟨a t + 10 ^ k, ?_, ⟨k, Or.inl ⟨rfl, ?_⟩⟩⟩
  · intro h
    have le : a t + 10 ^ k ≤ (terms t).toFinset.sup id :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
    unfold m at hk
    omega
  · rw [Nat.div_eq_of_lt (show a t < 10 ^ k by unfold m at hk; omega)]
    decide

theorem walk_injective : Function.Injective a := by
  have h (i j : ℕ) (lt : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact fun he => (choice j).1.1 ((history _ _).2 ⟨i, by omega, he⟩)
  intro i j e
  rcases lt_trichotomy i j with l|r|l
  · exact (h i j l e).elim
  · exact r
  · exact (h j i l e.symm).elim

lemma highNeighbor {k x : ℕ} (hx : x < 10 ^ k) : Adj x (10^k+x) := by
  refine ⟨k, Or.inl ⟨Nat.add_comm _ _, ?_⟩⟩
  rw [Nat.div_eq_of_lt hx]
  decide

lemma adj_symm {x y : ℕ} (h : Adj x y) : Adj y x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, hk.symm⟩

lemma smallest {k x : ℕ} (hx : x < 10 ^ (k + 1)) (y : ℕ) (hy : Adj x y) :
    x - 10 ^ k ≤ y := by
  obtain ⟨j,⟨h,_⟩|⟨h,_⟩⟩ := hy
  · rw [h]
    exact (Nat.sub_le x _).trans (Nat.le_add_right _ _)
  · have hle : j ≤ k := by
      by_contra! hn
      have : 10^(k+1) ≤ (10:ℕ)^j := Nat.pow_le_pow_right (by decide) hn
      omega
    have : 10^j ≤ (10:ℕ)^k := Nat.pow_le_pow_right (by decide) hle
    omega

lemma down {k x : ℕ} (lo : 10^k ≤ x) (hi : x < 10^(k+1)) : Adj x (x - 10^k) := by
  have h : (x - 10^k) / 10^k < 9 := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < (10:ℕ)^k by positivity)).2
    rw [pow_succ] at hi
    omega
  exact ⟨k, Or.inr ⟨by omega, by rw [Nat.mod_eq_of_lt (lt_trans h (by decide : 9 < 10))]; exact ne_of_lt h⟩⟩

lemma parent {t k : ℕ} (lo : 10^k ≤ a t) (hi : a t < 10^(k+1)) :
    a t - 10^k ∈ terms (t+1) := by
  by_cases h : a t - 10^k ∈ terms t
  · exact List.mem_cons_of_mem _ h
  have le := (choice t).2 (show a t - 10^k ∈ {y | y ∉ terms t ∧ Adj (a t) y} from
    ⟨h, down lo hi⟩)
  exact (history _ _).2 ⟨t+1, le_rfl, le_antisymm le (smallest hi _ (choice t).1.2)⟩

end DecimalWalk

namespace DecimalWalk
lemma skipped {t j : ℕ} (hx : a t < 9 * 10^j)
    (jump : a t + 10^j < a (t+1)) :
    ∃ i, i+1 = t ∧ a i = a t + 10^j := by
  have pos : 0 < (10:ℕ)^j := by positivity
  have adj : Adj (a t) (a t + 10^j) := by
    refine ⟨j, Or.inl ⟨rfl, ?_⟩⟩
    have q := (Nat.div_lt_iff_lt_mul pos).2 hx
    rw [Nat.mod_eq_of_lt (by omega : a t / 10^j < 10)]
    omega
  have old : a t + 10^j ∈ terms t := by
    by_contra h
    exact (not_le.mpr jump) ((choice t).2 ⟨h, adj⟩)
  obtain ⟨i, hi, eq⟩ := (history _ _).mp old
  have ne : i ≠ t := by rintro rfl; omega
  have above : 10^j ≤ a i := by omega
  have below : a i < 10^(j+1) := by rw [pow_succ]; omega
  obtain ⟨r, hr, er⟩ := (history _ _).mp (parent above below)
  have ht : r = t := walk_injective (by omega)
  exact ⟨i, by omega, eq⟩

theorem bound (t j : ℕ) (jump : a t + 10^(j+1) < a (t+1)) :
    9 * 10^j ≤ a t := by
  by_contra! small
  have pos : 0 < (10:ℕ)^j := by positivity
  rw [pow_succ] at jump
  obtain ⟨i, hi, ei⟩ := skipped small (by omega)
  obtain ⟨r, hr, er⟩ := skipped (j := j+1) (t := t)
    (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  rw [show r = i by omega, pow_succ] at er
  omega
end DecimalWalk
#print axioms DecimalWalk.bound

namespace DecimalWalk
theorem forcedPair (t j : ℕ) (h : a t < 9 * 10^j)
    (big : a t + 10^j < a (t+1)) :
    (∃ i, i+1 = t ∧ a i = a t + 10^j) ∧
    a (t+1) = a t + 10^(j+1) := by
  refine ⟨skipped h big, ?_⟩
  have small := le_of_not_gt (fun e => not_le.mpr h (bound t j e))
  obtain ⟨k, ⟨e,_⟩|⟨e,_⟩⟩ := (choice t).1.2
  · have lt : j < k := by
      by_contra! ge
      have : (10:ℕ)^k ≤ 10^j := Nat.pow_le_pow_right (by decide) ge
      omega
    have : (10:ℕ)^(j+1) ≤ 10^k := Nat.pow_le_pow_right (by decide) lt
    omega
  · have rev : a (t+1) ≤ a t := by rw [e]; exact Nat.le_add_right _ _
    omega

theorem afterDrop (t j : ℕ) (prev : a t ≠ a (t+1) + 10^j)
    (low : a (t+1) < 9 * 10^j) : a (t+2) ≤ a (t+1) + 10^j := by
  by_contra! step
  obtain ⟨i, hi, ei⟩ := skipped low step
  rw [show i = t by omega] at ei
  exact prev ei
end DecimalWalk
#print axioms DecimalWalk.forcedPair
#print axioms DecimalWalk.afterDrop
