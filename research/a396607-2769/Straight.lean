import Bend

namespace OMA.S_oeis_a396607

def Straight (s K : ℕ) : Prop :=
  (∀ i ≤ K, position (s+i) = ((position s).1+i,(position s).2)) ∨
  (∀ i ≤ K, position (s+i) = ((position s).1-i,(position s).2)) ∨
  (∀ i ≤ K, position (s+i) = ((position s).1,(position s).2+i)) ∨
  (∀ i ≤ K, position (s+i) = ((position s).1,(position s).2-i))

lemma line_no_diag {s K : ℕ} (h : Straight s K)
    {i j : ℕ} (u : i ≤ K) (v : j ≤ K) :
    ¬ DiagonallyAdjacent (position (s+i)) (position (s+j)) := by
  rcases h with h|h|h|h <;> simp [h i u,h j v,DiagonallyAdjacent]

lemma line_fork {s K q : ℕ} (h : Straight s K)
    (lo : 2 ≤ q) (hi : q+2 ≤ K) (p : ℤ × ℤ)
    (adj : DiagonallyAdjacent p (position (s+q))) :
    DiagonallyAdjacent p (position (s+(q-2))) ∨
    DiagonallyAdjacent p (position (s+(q+2))) := by
  rcases h with h|h|h|h <;>
    rw [h q (by omega)] at adj <;>
    rw [h (q-2) (by omega),h (q+2) hi] <;>
    simp only [DiagonallyAdjacent] at * <;> omega

lemma diag_symm {p r : ℤ × ℤ} (h : DiagonallyAdjacent p r) : DiagonallyAdjacent r p := by
  unfold DiagonallyAdjacent at *
  omega

theorem fill_hole {a : ℕ → ℕ} {n q K : ℕ} (lo : 2 ≤ q) (hi : q+2 ≤ K)
    (straight : Straight (bitOffset a n) K)
    (ok : PartialWindow a n K q) :
    Safe a n (window (bitOffset a n) 0 K) := by
  let s := bitOffset a n
  let old (i : ℕ) := (∃ j < n, OneAt (bitOffset a j) (a j) i)
  have prev (i : ℕ) (oi : old i) (j : ℕ) (u : j ≤ K) :
      ¬ DiagonallyAdjacent (position i) (position (s+j)) := by
    have nearby (m : ℕ) (b : m ≤ K) (ne : m ≠ q) :
        ¬ DiagonallyAdjacent (position i) (position (s+m)) :=
      ok _ (.inl oi) _ (.inr (.inr ⟨by unfold s;omega,by unfold s;omega,by unfold s;omega⟩))
    by_cases eq : j = q
    · subst j
      intro hit
      rcases line_fork straight lo hi _ hit with h|h
      · exact nearby _ (by omega) (by omega) h
      · exact nearby _ hi (by omega) h
    · exact nearby j u eq
  have cases' (i : ℕ) (b : old i ∨ i = s ∨ i ∈ window s 0 K) :
      old i ∨ ∃ t ≤ K, i = s+t := by
    rcases b with o|e|⟨l,h⟩
    · exact .inl o
    · exact .inr ⟨0,Nat.zero_le _,e⟩
    · exact .inr ⟨i-s,by omega,by omega⟩
  intro i bi j bj bad
  rcases cases' i bi with oi|⟨u,hu,rfl⟩ <;>
    rcases cases' j bj with oj|⟨v,hv,rfl⟩
  · exact ok _ (.inl oi) _ (.inl oj) bad
  · exact prev _ oi v hv bad
  · exact prev _ oj u hu (diag_symm bad)
  · exact line_no_diag straight hu hv bad

#print axioms fill_hole
end OMA.S_oeis_a396607
