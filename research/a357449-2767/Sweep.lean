import Half

namespace OMA.S_oeis_a357449

theorem departure {i m} (hi : 0 < i) (up : peak i < a i)
    (pos : 0 < m) (small : m ≤ peak i)
    (hole : ¬ (bin (m + peak i)).IsInfix (text i)) :
    m ∈ pre i ∧ a i ≤ peak i + 2*m := by
  refine ⟨?_, first_record_gap hi pos hole⟩
  by_contra fresh
  have c : m ∈ free i := ⟨pos, fresh, hole⟩
  have le := Nat.sInf_le c
  rw [← formula hi] at le
  omega

lemma pass {i j R m : ℕ} (h : i ≤ j) (right : m + peak i ≤ R)
    (beyond : R < m + peak j) :
    ∃ k, i ≤ k ∧ k < j ∧ peak k < a k ∧ m + peak k ≤ R ∧ R < m + peak (k+1) := by
  induction j,h using Nat.le_induction with
  | base => omega
  | succ k hk recu =>
    by_cases prev : m + peak k ≤ R
    · have pk := peak_step k
      exact ⟨k,hk,by omega,by omega,prev,beyond⟩
    · exact (recu (by omega)).imp fun t ⟨lo,lt,r⟩ => ⟨lo,by omega,r⟩

theorem sweep {i j L R : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (up : peak j < a j)
    (miss : ∀ t, L ≤ t → t ≤ R → ¬ (bin t).IsInfix (text j))
    (step : ∀ k, i ≤ k → k < j → peak (k+1) + L ≤ peak k + R + 1)
    {m : ℕ} (pos : 0 < m) (small : m ≤ peak i)
    (left : L ≤ m + peak j) (right : m + peak i ≤ R) : m ∈ pre j := by
  by_cases inRange : m + peak j ≤ R
  · exact (departure (hi.trans_le hij) up pos (small.trans (mono hij).1)
      (miss _ left inRange)).1
  obtain ⟨k,lo,lt,g,pr,nx⟩ := pass hij right (by omega)
  have bd := step k lo lt
  have no : ¬ (bin (m + peak k)).IsInfix (text k) :=
    fun p => miss _ (by omega) pr (p.trans (mono lt.le).2)
  exact (grow lt.le).subset (departure (hi.trans_le lo) g pos
    (small.trans (mono lo).1) no).1

theorem skip_interval {i j L R m : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (up : peak j < a j)
    (miss : ∀ t, L ≤ t → t ≤ R → ¬ (bin t).IsInfix (text j))
    (pos : 0 < m) (small : m ≤ peak i) (unused : m ∉ pre j)
    (left : L ≤ m + peak j) (right : m + peak i ≤ R)
    (nonempty : L ≤ R) :
    ∃ k, i ≤ k ∧ k < j ∧ m + peak k < L ∧ R < m + a k ∧
       a k + peak k ≤ 2*L := by
  have beyond : R < m + peak j := by
    by_contra! inRange
    exact unused (departure (hi.trans_le hij) up pos (small.trans (mono hij).1)
      (miss _ left inRange)).1
  obtain ⟨k,lo,lt,g,pr,nx⟩ := pass hij right beyond
  have bound : m + peak k < L := by
    by_contra! le
    exact unused ((grow lt.le).subset (departure (hi.trans_le lo) g pos
      (small.trans (mono lo).1) (fun p => miss _ le pr (p.trans (mono lt.le).2))).1)
  have no : ¬ (bin (L - peak k + peak k)).IsInfix (text k) := by
    rw [Nat.sub_add_cancel (by omega : peak k ≤ L)]
    exact fun p => miss L le_rfl nonempty (p.trans (mono lt.le).2)
  have upper := first_record_gap (hi.trans_le lo) (by omega : 0 < L - peak k) no
  rw [peak_step] at nx
  exact ⟨k,lo,lt,bound,by omega,by omega⟩
#print axioms departure
#print axioms sweep
#print axioms skip_interval
end OMA.S_oeis_a357449
