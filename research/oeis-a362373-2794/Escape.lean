import Late
namespace Late
open OMA.S_oeis_a362373
variable {f : ℕ → ℕ} {k n : ℕ}

theorem escape (hf : IsA362373 f) (k : ℕ) : ∃ N, ∀ n ≥ N, k < f n := by
  have bound (v : ℕ) : ∃ N, ∀ n ≥ N, f n ≠ v := by
    by_cases e : ∃ i, f i = v
    · obtain ⟨i,hi⟩ := e
      refine ⟨max (cutoff f v) i + 1, fun n hn h => ?_⟩
      have := unique hf (by omega : cutoff f v < n) h hi
      omega
    · exact ⟨0,fun n _ h => e ⟨n,h⟩⟩
  choose N hN using bound
  refine ⟨(Finset.range (k+1)).sup N,fun n hn => ?_⟩
  by_contra! h
  exact hN (f n) n (le_trans (Finset.le_sup (f := N)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))) hn) rfl

theorem hit_iff (hf : IsA362373 f) (k : ℕ) :
    (∃ n, f n = k) ↔ (∃ n ≤ cutoff f k, f n = k) ∨
      ∃ n > cutoff f k, Fresh f n ∧ f (n-1) = n+k := by
  constructor
  · rintro ⟨n,hn⟩
    rcases le_or_gt n (cutoff f k) with h|h
    · exact Or.inl ⟨n,h,hn⟩
    · obtain ⟨u,v,_⟩ := late hf h hn
      exact Or.inr ⟨n,h,u,v⟩
  · rintro (⟨n,_,e⟩|⟨n,h,u,e⟩)
    · exact ⟨n,e⟩
    by_contra no
    have pos := (past_cutoff h).1
    have sub : f (n-1) - n = k := by omega
    have guard : n ≤ f (n-1) ∧ ∀ j < n, f j ≠ f (n-1) - n := by
      rw [sub]
      exact ⟨by omega,fun j _ hj => no ⟨j,hj⟩⟩
    have r := (hf.2 n (by omega)).2 u
    rw [if_pos guard,sub] at r
    exact no ⟨n,r⟩
#print axioms escape
#print axioms hit_iff
end Late
