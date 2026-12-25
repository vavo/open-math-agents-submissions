import All
open OMA.S_mo_404618 Function
namespace OMA.Chase.Wide
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def latency : ℕ → ℕ
  | 0 => 2189
  | 2 => 2053
  | 4 => 2717
  | 6 => 1981
  | 8 => 2717
  | 10 => 3833
  | 12 => 2721
  | 14 => 2873
  | 16 => 2285
  | 18 => 2281
  | 20 => 2125
  | 22 => 2269
  | 24 => 2165
  | 26 => 2357
  | 28 => 2529
  | 30 => 2457
  | 32 => 2549
  | 34 => 2949
  | 36 => 7541
  | 38 => 6861
  | 40 => 12257
  | 44 => 5625
  | 46 => 6689
  | 48 => 4969
  | 50 => 12761
  | 56 => 3765
  | 60 => 3865
  | 62 => 3957
  | 64 => 4049
  | 66 => 4141
  | 68 => 4249
  | 70 => 4333
  | 72 => 4445
  | 74 => 8261
  | 76 => 5065
  | 78 => 5433
  | 80 => 5213
  | 82 => 7445
  | 84 => 8497
  | 88 => 5665
  | 90 => 5609
  | _ => 0

theorem diagonal_period (s n : ℕ) (hs : s ≤ 90) (he : s % 2 = 0)
    (h : s ≠ 42 ∧ s ≠ 52 ∧ s ≠ 54 ∧ s ≠ 58 ∧ s ≠ 86)
    (hq : Quick ((latency s + 1 + 104*n)%92))
    (T : ℕ) (hT : IsLeast {t | 0 < t ∧ Returns (0,0) (right s n) t} T) :
    ∃ k : ℕ, T = 4 * (2*k+1) := by
  refine result (s:=s) (m:=latency s) ?_ n hq T hT
  have cover : ∀ x : Fin 91, x.val % 2 = 0 →
      (x.val ≠ 42 ∧ x.val ≠ 52 ∧ x.val ≠ 54 ∧ x.val ≠ 58 ∧ x.val ≠ 86) →
      x.val = 0 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 10 ∨ x.val = 12 ∨ x.val = 14 ∨ x.val = 16 ∨ x.val = 18 ∨ x.val = 20 ∨ x.val = 22 ∨ x.val = 24 ∨ x.val = 26 ∨ x.val = 28 ∨ x.val = 30 ∨ x.val = 32 ∨ x.val = 34 ∨ x.val = 36 ∨ x.val = 38 ∨ x.val = 40 ∨ x.val = 44 ∨ x.val = 46 ∨ x.val = 48 ∨ x.val = 50 ∨ x.val = 56 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 ∨ x.val = 78 ∨ x.val = 80 ∨ x.val = 82 ∨ x.val = 84 ∨ x.val = 88 ∨ x.val = 90 := by decide +kernel
  have a := cover ⟨s,by omega⟩ he h
  dsimp only at a
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok2
  · exact ok4
  · exact ok6
  · exact ok8
  · exact ok10
  · exact ok12
  · exact ok14
  · exact ok16
  · exact ok18
  · exact ok20
  · exact ok22
  · exact ok24
  · exact ok26
  · exact ok28
  · exact ok30
  · exact ok32
  · exact ok34
  · exact ok36
  · exact ok38
  · exact ok40
  · exact ok44
  · exact ok46
  · exact ok48
  · exact ok50
  · exact ok56
  · exact ok60
  · exact ok62
  · exact ok64
  · exact ok66
  · exact ok68
  · exact ok70
  · exact ok72
  · exact ok74
  · exact ok76
  · exact ok78
  · exact ok80
  · exact ok82
  · exact ok84
  · exact ok88
  · exact ok90

#print axioms diagonal_period
end OMA.Chase.Wide
