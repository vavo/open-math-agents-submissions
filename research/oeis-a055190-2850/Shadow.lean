import Clock
namespace OMA.S_oeis_a055190

theorem growth {t v : ℕ} (p : 0 < C t v) : C t v < C (t+1) v := by
  rw [update,if_pos p]
  omega

theorem mono {i j v : ℕ} (h : i ≤ j) : C i v ≤ C j v := by
  induction h with
  | refl => omega
  | step _ ih => rw [update]; omega

theorem hitBound (L : List ℕ) (f : ℕ → ℕ) (p q v : ℕ)
    (few : ∀ w, f w = v → w = p ∨ w = q) :
    (L.map f).count v ≤ (if f p = v then L.count p else 0) +
      (if f q = v then L.count q else 0) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    by_cases h : f a = v
    · rcases few a h with rfl|rfl <;> simp [h] at ih ⊢ <;> split_ifs at * <;> omega
    · simp [h];split_ifs at * <;> omega

def slot (t p v : ℕ) : ℕ := if v < C t p then 1 else 0

theorem slotCost (t p v : ℕ) (hv : 0 < v) :
    slot t p v + (if C t p = v then 1 else 0) ≤ slot (t+1) p v := by
  have hm : C t p ≤ C (t+1) p := mono (by omega)
  have g := @growth t p
  unfold slot
  split_ifs <;> omega

theorem budget (b v p q s : ℕ) (hv : 0 < v)
    (top : ∀ w, w ≠ p → w ≠ q → C (b+s) w < v) :
    reports b v (s+1) ≤ slot (b+s+1) p v + slot (b+s+1) q v := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have prev : reports b v s ≤ slot (b+s) p v + slot (b+s) q v := by
      cases s with
      | zero => simp [reports]
      | succ j =>
        apply ih j (by omega)
        intro w hp hq
        have h : C (b+j) w ≤ C (b+(j+1)) w := mono (by omega)
        exact Nat.lt_of_le_of_lt h (top w hp hq)
    have e : R (b+s) v ≤ (if C (b+s) p = v then 1 else 0) +
        (if C (b+s) q = v then 1 else 0) := by
      unfold R
      have hh := hitBound (written (b+s)).reverse.dedup.reverse (C (b+s)) p q v (by
        intro w hw
        by_cases hp : w = p
        · exact Or.inl hp
        by_cases hq : w = q
        · exact Or.inr hq
        have := top w hp hq
        omega)
      simp only [List.count_reverse,List.count_dedup] at hh
      apply Nat.le_trans hh
      split_ifs at * <;> omega
    rw [reports]
    have ep := slotCost (b+s) p v hv
    have eq := slotCost (b+s) q v hv
    omega

theorem shadow {b p q v m : ℕ} (h : Fresh b v) (hm : 1 < m)
    (peak : C b p = v) (hv : 0 < v)
    (top : ∀ w, w ≠ p → w ≠ q → C (b+(m-1)) w < v)
    (miss : ∀ t, m ∉ written t) : C (b+(m-1)) q = v := by
  have few : reports b v m ≤ 2 := by
    have H := budget b v p q (m-1) hv top
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at H
    unfold slot at H
    split_ifs at H <;> omega
  have eq := (twoReports h hm miss few).2
  have hit : 0 < R (b+(m-1)) v := by omega
  unfold R at hit
  obtain ⟨w,_,ew⟩ := List.mem_map.mp (List.count_pos_iff.mp hit)
  have hp := growth (show 0 < C b p by omega)
  have hle : C (b+1) p ≤ C (b+(m-1)) p := mono (by omega)
  have ne : w ≠ p := by intro e; subst w; omega
  by_cases eqw : w = q
  · subst w; exact ew
  · have := top w ne eqw; omega

#print axioms shadow
end OMA.S_oeis_a055190
