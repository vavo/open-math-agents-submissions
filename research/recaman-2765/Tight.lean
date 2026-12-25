import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card
namespace OMA.S_recaman_witness_descent

/-- A walk: `u (t + 1) = u t + 1` or `u (t + 1) = u t - 1` at every time `t`. -/
def IsWalk (u : ℕ → ℤ) : Prop :=
  ∀ t : ℕ, u (t + 1) = u t + 1 ∨ u (t + 1) = u t - 1

/-- The condition of Definition 3.1 on times `s` and `t`: `u t = u s + 1` and
`∑_{s ≤ i < t} (u i - u s) = -1`. A time `s < t` satisfying it witnesses step `t`. -/
abbrev WitnessCond (u : ℕ → ℤ) (s t : ℕ) : Prop :=
  u t = u s + 1 ∧ ∑ i ∈ Finset.Ico s t, (u i - u s) = -1

/-- Step `t` (from `u t` to `u (t + 1)`) has a witness: some time `s < t` witnesses it. -/
abbrev HasWitness (u : ℕ → ℤ) (t : ℕ) : Prop :=
  ∃ s < t, WitnessCond u s t

/-- `W u N`: the number of up-steps among the first `N` steps (`t < N`) that have a witness. -/
def W (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t).card

/-- `D u N`: the number of down-steps among the first `N` steps (`t < N`). -/
def D (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun t => u (t + 1) = u t - 1).card

variable {u : ℕ → ℤ} {n : ℕ}

def A (u : ℕ → ℤ) (s t : ℕ) := ∑ i ∈ Finset.Ico s t, (u i - u s)

lemma stepA {s t : ℕ} (h : s ≤ t) : A u s (t+1) = A u s t + (u t - u s) :=
  Finset.sum_Ico_succ_top h _

lemma selfA {s : ℕ} : A u s s = 0 := by simp [A]

def Good (u : ℕ → ℤ) (n : ℕ) := ∀ s < n, u s < u n ∧ 0 ≤ A u s n

lemma calcW (u : ℕ → ℤ) (n : ℕ) : W u (n+1) =
    W u n + if u (n+1) = u n + 1 ∧ HasWitness u n then 1 else 0 := by
  simp only [W, Finset.range_add_one, Finset.filter_insert]
  split <;> simp_all

lemma calcD (u : ℕ → ℤ) (n : ℕ) : D u (n+1) =
    D u n + if u (n+1) = u n - 1 then 1 else 0 := by
  simp only [D, Finset.range_add_one, Finset.filter_insert]
  split <;> simp_all

set_option maxHeartbeats 2000000

lemma single (g : Good u n) (e : W u n = D u n)
    (h1 : u (n+1) = u n + 1)
    : Good u (n+1) ∧ W u (n+1) = D u (n+1) := by
  have w0 : ¬ HasWitness u n := by
    rintro ⟨s, lt, ht, ar⟩
    change A u s _ = -1 at ar
    by_cases b : s < n
    · have gs := g s b
      omega
    omega
  constructor
  · intro s lt
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA]
      omega
    have opts : s = n := by omega
    rcases opts with rfl
    simp (disch := omega) only [selfA, stepA]
    omega
  · simp (disch := omega) only [calcW, calcD, w0, and_false, if_false, if_neg]
    omega

lemma four (g : Good u n) (e : W u n = D u n)
    (h1 : u (n+1) = u n - 1)
    (h2 : u (n+2) = u n)
    (h3 : u (n+3) = u n + 1)
    (h4 : u (n+4) = u n + 2)
    : Good u (n+4) ∧ W u (n+4) = D u (n+4) := by
  have w1 : ¬ HasWitness u (n+1) := by
    rintro ⟨s, lt, ht, ar⟩
    change A u s _ = -1 at ar
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA] at ar
      omega
    have opts : s = n := by omega
    rcases opts with rfl
    simp (disch := omega) only [selfA, stepA] at ar
    omega
  have w2 : ¬ HasWitness u (n+2) := by
    rintro ⟨s, lt, ht, ar⟩
    change A u s _ = -1 at ar
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA] at ar
      omega
    have opts : s = n ∨ s = (n+1) := by omega
    rcases opts with rfl | rfl <;>
      simp (disch := omega) only [selfA, stepA] at ar <;> omega
  have w3 : HasWitness u (n+3) := by
    refine ⟨n, by omega, by omega, ?_⟩
    change A u _ _ = -1
    simp (disch := omega) only [selfA, stepA]
    omega
  constructor
  · intro s lt
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA]
      omega
    have opts : s = n ∨ s = (n+1) ∨ s = (n+2) ∨ s = (n+3) := by omega
    rcases opts with rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [selfA, stepA] <;> omega
  · simp (disch := omega) only [Nat.add_assoc, Nat.reduceAdd, calcW, calcD, w1, w2, w3, and_false, and_true, if_false, if_neg, if_pos]
    omega

lemma ten (g : Good u n) (e : W u n = D u n)
    (h1 : u (n+1) = u n - 1)
    (h2 : u (n+2) = u n - 2)
    (h3 : u (n+3) = u n - 1)
    (h4 : u (n+4) = u n)
    (h5 : u (n+5) = u n + 1)
    (h6 : u (n+6) = u n + 2)
    (h7 : u (n+7) = u n + 1)
    (h8 : u (n+8) = u n + 2)
    (h9 : u (n+9) = u n + 3)
    (h10 : u (n+10) = u n + 4)
    : Good u (n+10) ∧ W u (n+10) = D u (n+10) := by
  have w2 : ¬ HasWitness u (n+2) := by
    rintro ⟨s, lt, ht, ar⟩
    change A u s _ = -1 at ar
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA] at ar
      omega
    have opts : s = n ∨ s = (n+1) := by omega
    rcases opts with rfl | rfl <;>
      simp (disch := omega) only [selfA, stepA] at ar <;> omega
  have w3 : ¬ HasWitness u (n+3) := by
    rintro ⟨s, lt, ht, ar⟩
    change A u s _ = -1 at ar
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA] at ar
      omega
    have opts : s = n ∨ s = (n+1) ∨ s = (n+2) := by omega
    rcases opts with rfl | rfl | rfl <;>
      simp (disch := omega) only [selfA, stepA] at ar <;> omega
  have w4 : HasWitness u (n+4) := by
    refine ⟨(n+1), by omega, by omega, ?_⟩
    change A u _ _ = -1
    simp (disch := omega) only [selfA, stepA]
    omega
  have w5 : ¬ HasWitness u (n+5) := by
    rintro ⟨s, lt, ht, ar⟩
    change A u s _ = -1 at ar
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA] at ar
      omega
    have opts : s = n ∨ s = (n+1) ∨ s = (n+2) ∨ s = (n+3) ∨ s = (n+4) := by omega
    rcases opts with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [selfA, stepA] at ar <;> omega
  have w7 : HasWitness u (n+7) := by
    refine ⟨n, by omega, by omega, ?_⟩
    change A u _ _ = -1
    simp (disch := omega) only [selfA, stepA]
    omega
  have w8 : ¬ HasWitness u (n+8) := by
    rintro ⟨s, lt, ht, ar⟩
    change A u s _ = -1 at ar
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA] at ar
      omega
    have opts : s = n ∨ s = (n+1) ∨ s = (n+2) ∨ s = (n+3) ∨ s = (n+4) ∨ s = (n+5) ∨ s = (n+6) ∨ s = (n+7) := by omega
    rcases opts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [selfA, stepA] at ar <;> omega
  have w9 : HasWitness u (n+9) := by
    refine ⟨(n+6), by omega, by omega, ?_⟩
    change A u _ _ = -1
    simp (disch := omega) only [selfA, stepA]
    omega
  constructor
  · intro s lt
    by_cases b : s < n
    · have gs := g s b
      simp (disch := omega) only [stepA]
      omega
    have opts : s = n ∨ s = (n+1) ∨ s = (n+2) ∨ s = (n+3) ∨ s = (n+4) ∨ s = (n+5) ∨ s = (n+6) ∨ s = (n+7) ∨ s = (n+8) ∨ s = (n+9) := by omega
    rcases opts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [selfA, stepA] <;> omega
  · simp (disch := omega) only [Nat.add_assoc, Nat.reduceAdd, calcW, calcD, w2, w3, w4, w5, w7, w8, w9, and_false, and_true, if_false, if_neg, if_pos]
    omega

/-- A prefix generated by the blocks +, -+++ and --++++-+++. -/
inductive Blocks (u : ℕ → ℤ) : ℕ → Prop
  | nil : Blocks u 0
  | one {n : ℕ} (prev : Blocks u n)
      (h1 : u (n+1) = u n + 1)
      : Blocks u (n+1)
  | short {n : ℕ} (prev : Blocks u n)
      (h1 : u (n+1) = u n - 1)
      (h2 : u (n+2) = u n)
      (h3 : u (n+3) = u n + 1)
      (h4 : u (n+4) = u n + 2)
      : Blocks u (n+4)
  | long {n : ℕ} (prev : Blocks u n)
      (h1 : u (n+1) = u n - 1)
      (h2 : u (n+2) = u n - 2)
      (h3 : u (n+3) = u n - 1)
      (h4 : u (n+4) = u n)
      (h5 : u (n+5) = u n + 1)
      (h6 : u (n+6) = u n + 2)
      (h7 : u (n+7) = u n + 1)
      (h8 : u (n+8) = u n + 2)
      (h9 : u (n+9) = u n + 3)
      (h10 : u (n+10) = u n + 4)
      : Blocks u (n+10)

theorem tight (hb : Blocks u n) : Good u n ∧ W u n = D u n := by
  induction hb with
  | nil => simp [Good, W, D]
  | one _ h ih => exact single ih.1 ih.2 h
  | short _ a b c d ih => exact four ih.1 ih.2 a b c d
  | long _ a b c d e f g h i j ih => exact ten ih.1 ih.2 a b c d e f g h i j

#print axioms tight
end OMA.S_recaman_witness_descent
