import Long
open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1
namespace Signed
variable (a d : ℤ)
lemma force (ha : 0 ≤ a) {v u : ℤ} (hv : 0 < v) (hu : 0 < u)
    (before : time a d v < time a d u) (lt : u < follow a d v) :
    ∃ j ≤ time a d v, y a d j = u-v := by
  by_contra! miss
  apply lt.not_ge
  apply greedy_le _ _ _ _ hu
  · intro j hj eq
    have := x_injective a d (eq.trans (at_time a d ha hu).symm)
    omega
  · intro i hi;rw [at_time a d ha hv];exact miss i hi

theorem absoluteBy (ha : 0 ≤ a) (t : ℤ) (ht : 0 < t) :
    ∃ j : ℕ, (j:ℤ) ≤ 12288*t+4113 ∧ (y a d j = t ∨ y a d j = -t) := by
  obtain ⟨i,hi,sz,_,_,u,v⟩ := longPairs a d ha t ht ∅
  rw [Finset.card_empty] at sz
  have pos : 0 < i+t := by omega
  rcases lt_trichotomy (time a d i) (time a d (i+t)) with h|h|h
  · obtain ⟨j,hj,e⟩ := force a d ha hi pos h u
    have := deadline a d ha i hi
    exact ⟨j,by omega,.inl (by omega)⟩
  · have eq := congrArg (x a d) h
    rw [at_time a d ha hi,at_time a d ha pos] at eq
    omega
  · obtain ⟨j,hj,e⟩ := force a d ha pos hi h (by omega)
    have := deadline a d ha (i+t) pos
    exact ⟨j,by omega,.inr (by omega)⟩
#print axioms absoluteBy
end Signed
