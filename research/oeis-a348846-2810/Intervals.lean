import Record

namespace MarkRecord

open Event

/-- Reachable backlog interval. -/
abbrev Band := ℤ × ℤ

def updateBand (s : Band) : Event → Band
  | ordinary => if s.1 = 0 then (if s.2 = 0 then 1 else 0, max 1 (s.2-1))
      else (s.1-1, s.2-1)
  | special => (max 1 s.1, max 1 s.2)
  | incoming => (s.1+1,s.2+1)
  | skip => s

def inside (s : Band) (x : ℤ) := s.1 ≤ x ∧ x ≤ s.2

theorem next_exact (s : Band) (h : 0 ≤ s.1) (le : s.1 ≤ s.2) (e : Event) (x : ℤ) :
    inside (updateBand s e) x ↔ ∃ b, inside s b ∧ step b e = x := by
  constructor
  · cases e with
    | ordinary =>
      simp only [updateBand,inside]
      split_ifs <;> intro h'
      all_goals
        by_cases t : s.1 = 0 ∧ x = 1
        · exact ⟨0, by omega, by simp [step,t.2]⟩
        · refine ⟨x+1, by omega, ?_⟩
          simp only [step]
          split <;> omega
    | special =>
      simp only [updateBand,inside]
      intro hx
      by_cases z : s.2 = 0
      · exact ⟨0, by omega, by simp only [step]; omega⟩
      · exact ⟨x, by omega, by simp only [step]; omega⟩
    | incoming =>
      simp only [updateBand,inside]
      exact fun _ => ⟨x-1,by omega,by simp [step]⟩
    | skip => exact fun h => ⟨x,h,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    unfold inside at *
    cases e <;> simp only [updateBand,step] <;> (try split_ifs) <;> omega

theorem optional_exact (s : Band) (le : s.1 ≤ s.2) (x : ℤ) :
    inside (s.1,s.2+1) x ↔ ∃ b, inside s b ∧ (x=b ∨ x=b+1) := by
  unfold inside
  constructor
  · intro hx
    by_cases h : x ≤ s.2
    · exact ⟨x,by omega,Or.inl rfl⟩
    · exact ⟨x-1,by omega,by omega⟩
  · rintro ⟨b,hb,hx⟩
    omega

#print axioms next_exact
#print axioms optional_exact
end MarkRecord
