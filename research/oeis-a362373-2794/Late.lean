import Source
namespace Late
open OMA.S_oeis_a362373
variable {f : ℕ → ℕ} {k n : ℕ}

def Fresh (f : ℕ → ℕ) (n : ℕ) : Prop := ¬ ∃ j, j < n ∧ f j = n

def cutoff (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  max k ((Finset.range (k+1)).sup f)

theorem past_cutoff (h : cutoff f k < n) : k < n ∧ ∀ j ≤ k, f j < n := by
  rw [cutoff, max_lt_iff] at h
  exact ⟨h.1, fun j hj => lt_of_le_of_lt
    (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))) h.2⟩

theorem late (hf : IsA362373 f) (h : cutoff f k < n) (e : f n = k) :
    Fresh f n ∧ f (n-1) = n+k ∧ ∀ j < n, f j ≠ k := by
  obtain ⟨kn,pre⟩ := past_cutoff h
  obtain ⟨sum,step⟩ := hf.2 n (by omega)
  have fresh : Fresh f n := by
    intro seen
    obtain ⟨j,hj,eq⟩ := seen
    have big : k < j := by
      by_contra! le
      have := pre j le
      omega
    have mem : j ∈ (Finset.range n).filter (fun i => f i = n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,eq⟩
    have bound : j ≤ f n := by
      rw [sum ⟨j,hj,eq⟩]
      exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) mem
    omega
  refine ⟨fresh, ?_⟩
  specialize step fresh
  split at step
  · rename_i guard
    have below := guard.1
    have sub : f (n-1) - n = k := by omega
    exact ⟨by omega, sub ▸ guard.2⟩
  · omega

theorem unique (hf : IsA362373 f) {m : ℕ} (hm : cutoff f k < m)
    (em : f m = k) (en : f n = k) : m = n := by
  rcases lt_trichotomy m n with lt|eq|gt
  · exact ((late hf (hm.trans lt) en).2.2 m lt em).elim
  · exact eq
  · exact ((late hf hm em).2.2 n gt en).elim
#print axioms unique
end Late
