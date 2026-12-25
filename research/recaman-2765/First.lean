import Tight
namespace OMA.S_recaman_witness_descent
variable {u : ℕ → ℤ} {s t : ℕ}

/-- The initial height plus the number of unwitnessed rises. -/
def budget (u : ℕ → ℤ) (n : ℕ) := u n + (D u n : ℤ) - W u n

lemma increasing (walk : IsWalk u) : Monotone (budget u) := by
  apply monotone_nat_of_le_succ
  intro n
  have := walk n
  unfold budget
  rw [calcW, calcD]
  split <;> split <;> omega

lemma fall (bound : ∀ i, s ≤ i → i < t → u i ≤ u s)
    (le : s ≤ t) : A u s t ≤ 0 := by
  induction t, le using Nat.le_induction with
  | base => rw [selfA]
  | succ j hj ih =>
    rw [stepA hj]
    have := ih (fun i hi lt => bound i hi (by omega))
    have := bound j hj (by omega)
    omega

lemma tiny (walk : IsWalk u) (st : s < t) (wc : WitnessCond u s t)
    (bound : ∀ i, s ≤ i → i < t → u i ≤ u s) :
    t = s+3 ∧ u (s+1) = u s - 1 ∧ u (s+2) = u s := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨ht, ar⟩ := wc
  change A u s (r+1) = -1 at ar
  rw [stepA (by omega)] at ar
  have hr := bound r (by omega) (by omega)
  have wr := walk r
  change u (r+1) = u s + 1 at ht
  have eqr : u r = u s := by omega
  have rbig : s < r := by
    by_contra! h
    have : r = s := by omega
    subst r
    rw [selfA] at ar
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [stepA (by omega)] at ar
  have hj := bound j (by omega) (by omega)
  have wj := walk j
  change u (j+1) = u s at eqr
  have eqj : u j = u s - 1 := by omega
  have jbig : s < j := by
    by_contra! h
    have : j = s := by omega
    subst j
    omega
  have fj : A u s j = 0 := by omega
  have same : j = s+1 := by
    by_contra! h
    have f : ∀ k, s ≤ k → k ≤ j → A u s k = 0 := by
      intro k sk kj
      induction kj using Nat.decreasingInduction with
      | self => exact fj
      | of_succ i ij ih =>
        have hi := sk
        have v := ih (by omega)
        rw [stepA hi] at v
        have := bound i hi (by omega)
        have := fall (u:=u) (s:=s) (t:=i) (fun a ha l => bound a ha (by omega)) hi
        omega
    have e := f (s+2) (by omega) (by omega)
    rw [stepA (by omega), stepA (by omega), selfA] at e
    have := walk s
    omega
  subst j
  exact ⟨rfl, eqj, eqr⟩

/-- Only a short witness or a repeated tie at the same height can cause
the first violation. The bound on budget counts unwitnessed rises. -/
theorem first (walk : IsWalk u) (before : ∀ i ≤ t, W u i ≤ D u i)
    (bad : D u (t+1) < W u (t+1)) :
    W u t = D u t ∧ u (t+1) = u t + 1 ∧ HasWitness u t ∧
    ∀ s < t, WitnessCond u s t →
      budget u t - budget u s ≤ 1 ∧
      ((t = s+3 ∧ u (s+1) = u s - 1 ∧ u (s+2) = u s) ∨
        ∃ i, s ≤ i ∧ i < t ∧ u i = u t ∧ W u i = D u i ∧ budget u i = budget u t) := by
  have ok := before t le_rfl
  rw [calcW, calcD] at bad
  by_cases good : u (t+1) = u t + 1 ∧ HasWitness u t
  · rw [if_pos good] at bad
    have tie : W u t = D u t := by split at bad <;> omega
    refine ⟨tie, good.1, good.2, ?_⟩
    intro s st wc
    have ht := wc.1
    constructor
    · have := before s st.le
      unfold budget
      omega
    by_cases low : ∀ i, s ≤ i → i < t → u i ≤ u s
    · exact Or.inl (tiny walk st wc low)
    push Not at low
    obtain ⟨i, si, it, gt⟩ := low
    have := before i it.le
    have m := increasing walk it.le
    right
    refine ⟨i, si, it, ?_⟩
    unfold budget at *
    omega
  · rw [if_neg good] at bad
    split at bad <;> omega

def key (u : ℕ → ℤ) (s : ℕ) (offset area : ℤ) :=
  ∃ r < s, u r = u s - offset ∧ A u r s = area

lemma twoKeys (pre : W u s ≤ D u s) (tie : W u (s+3) = D u (s+3))
    (lo : u (s+1) = u s - 1) (mid : u (s+2) = u s)
    (hi : u (s+3) = u s + 1) :
    (W u s = D u s ∧ (key u s 2 (-3) ∨ key u s 1 (-2))) ∨
    (W u s + 1 = D u s ∧ key u s 2 (-3) ∧ key u s 1 (-2)) := by
  have k₁ : HasWitness u (s+1) → key u s 2 (-3) := by
    rintro ⟨r, lt, ht, ar⟩
    have rs : r < s := by
      by_contra! h
      have : r = s := by omega
      subst r
      omega
    change A u r (s+1) = -1 at ar
    rw [stepA rs.le] at ar
    exact ⟨r, rs, by omega, by omega⟩
  have k₂ : HasWitness u (s+2) → key u s 1 (-2) := by
    rintro ⟨r, lt, ht, ar⟩
    change A u r (s+2) = -1 at ar
    have rs : r < s := by
      by_contra! h
      have : r = s ∨ r = s+1 := by omega
      rcases this with rfl | rfl
      · omega
      · rw [stepA (by omega), selfA] at ar
        omega
    rw [stepA (by omega), stepA rs.le] at ar
    exact ⟨r, rs, by omega, by omega⟩
  simp (disch := omega) only [Nat.add_assoc, Nat.reduceAdd, calcW, calcD, if_pos, if_neg] at tie
  split at tie <;> split at tie
  · rename_i a b
    exact Or.inr ⟨by omega, k₁ a.2, k₂ b.2⟩
  · rename_i a _
    exact Or.inl ⟨by omega, Or.inl (k₁ a.2)⟩
  · rename_i _ b
    exact Or.inl ⟨by omega, Or.inr (k₂ b.2)⟩
  · omega

#print axioms first
#print axioms twoKeys
end OMA.S_recaman_witness_descent
