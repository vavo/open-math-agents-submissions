import Lift

namespace OMA.S_oeis_a357449

lemma twice {u : ℕ} (hu : 0 < u) : bin (2*u) = bin u ++ [0] := by
  simp only [bin, if_neg hu.ne', if_neg (show 2*u ≠ 0 by omega),
    Nat.digits_base_mul (by decide : 1 < 2) hu,List.reverse_cons]

lemma past_peak {i k : ℕ} (hi : 0 < i) (large : peak i < k) (lt : k < a i) :
    (bin (k + peak i)).IsInfix (text i) := by
  by_contra absent
  have cand : k ∈ free i :=
    ⟨by omega,fun mem => (Nat.not_le_of_lt large) (peak_bound mem),absent⟩
  have t := Nat.sInf_le cand
  rw [← formula hi] at t
  omega

lemma first_record_gap {i h : ℕ} (hi : 0 < i) (hh : 0 < h)
    (no : ¬ (bin (h+peak i)).IsInfix (text i)) :
    a i ≤ peak i + 2*h := by
  by_contra! lt
  have lower := past_peak hi (show peak i < peak i + 2*h by omega) lt
  rw [show peak i + 2*h + peak i = 2*(h+peak i) by omega, twice (by omega)] at lower
  exact no (List.infix_append_left.trans lower)

theorem half {i h : ℕ} (hi : 0 < i) (hh : 0 < h) (jump : a i = peak i + 2*h) :
    ¬ (bin (h+peak i) ++ [0]).IsInfix (text i) ∧
    (h ∈ pre i ∧ Front i h ∨
      (bin (h+peak i)).IsInfix (text i)) := by
  have no := (legal hi).2.2
  rw [show a i+peak i = 2*(h+peak i) by omega, twice (by omega)] at no
  refine ⟨no,?_⟩
  by_cases seen : (bin (h+peak i)).IsInfix (text i)
  · exact .inr seen
  left
  have front : Front i h := by
    refine ⟨seen,fun k hk lt => ?_⟩
    by_contra neg
    have := first_record_gap hi hk neg
    omega
  have mem := front_mem hi hh front
  rw [pre, List.mem_append, List.mem_singleton] at mem
  change h ∈ pre i ∨ h = a i at mem
  exact ⟨mem.resolve_right (by omega),front⟩
#print axioms half
end OMA.S_oeis_a357449
