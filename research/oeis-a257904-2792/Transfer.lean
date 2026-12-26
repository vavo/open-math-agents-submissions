import Trail
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1

namespace Trail
def Hit (h a d : ℤ) (n : ℕ) := ∃ i ≤ n, dSeq a d i = h

theorem first {b e : ℤ} (hb : 2 ≤ b) (he : 0 ≤ e) : aSeq b e 1 = 1 := by
  have h : 1 ≤ aSeq b e 1 := a_pos b e 0
  by_contra hn
  have hf : ∀ i ≤ 0, aSeq b e i ≠ 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [a_zero]; omega
  obtain ⟨j,hj,heq⟩ := Front.skip (by decide : (0:ℤ)<1) hf (show 1 < aSeq b e 1 by omega)
  obtain rfl : j = 0 := by omega
  rw [d_zero,a_zero] at heq
  omega

theorem box (a d : ℤ) (n : ℕ) : ∃ B : ℤ, 2 ≤ B ∧ ∀ i < n,
    aSeq a d (i+1) < B ∧ dSeq a d (i+1) < B ∧ 1-B < dSeq a d (i+1) := by
  induction n with
  | zero => exact ⟨2,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨max B (max (aSeq a d (n+1)+1) (max (dSeq a d (n+1)+1)
      (2-dSeq a d (n+1)))),by omega,?_⟩
    intro i hi
    by_cases h : i=n
    · subst i; omega
    · have := hb i (by omega); omega

theorem extend {h a d : ℤ} {n : ℕ} (hn : h ≠ 0) (hit : Hit h a d n) :
    ∃ B : ℤ, ∀ b e : ℤ, 0 ≤ e → (b=a ∨ a=1 ∧ B ≤ b) →
      (e=d ∨ d=0 ∧ B ≤ e) → Hit h b e (n+1) := by
  obtain ⟨B,hB,hbox⟩ := box a d n
  refine ⟨B,?_⟩
  intro b e he hb hd
  have cover (r : ℕ) : d = 0 ∨ ∃ j ≤ r, dSeq b e j = d := by
    rcases hd with heq | ⟨hz,_⟩
    · exact Or.inr ⟨0,Nat.zero_le _,(d_zero b e).trans heq⟩
    · exact Or.inl hz
  have away (i : ℕ) (hi : i < n) : e ≠ dSeq a d (i+1) := by
    have hf := d_fresh a d i 0 (Nat.zero_le i)
    rw [d_zero] at hf
    have := hbox i hi
    omega
  suffices ∃ r ≤ 1, Follows a d b e r n by
    obtain ⟨r,hr,_,hv⟩ := this
    obtain ⟨j,hj,hj'⟩ := hit
    cases j with
    | zero =>
      rw [d_zero] at hj'
      exact ⟨0,by omega,by rw [d_zero]; omega⟩
    | succ i => exact ⟨r+i+1,by omega,(hv i (by omega)).trans hj'⟩
  rcases hb with rfl | ⟨ha,hb⟩
  · refine ⟨0,by omega,liftRun (a_zero b e) (cover 0) ?_ ?_⟩
    · intro i hi j hj
      obtain rfl : j=0 := by omega
      have hf := a_fresh b d i 0 (Nat.zero_le i)
      rw [a_zero] at hf ⊢
      exact hf
    · intro i hi j hj
      obtain rfl : j=0 := by omega
      rw [d_zero]; exact away i hi
  · refine ⟨1,le_rfl,liftRun ((first (by omega : 2 ≤ b) he).trans ha.symm) (cover 1) ?_ ?_⟩
    · intro i hi j hj
      have := hbox i hi
      have hf := a_fresh a d i 0 (Nat.zero_le i)
      rw [a_zero] at hf
      rcases show j=0 ∨ j=1 by omega with rfl | rfl
      · rw [a_zero]; omega
      · rw [first (by omega) he]; omega
    · intro i hi j hj
      have := hbox i hi
      rcases show j=0 ∨ j=1 by omega with rfl | rfl
      · rw [d_zero]; exact away i hi
      · rw [d_succ,first (by omega) he,a_zero]; omega
#print axioms extend
end Trail
