import Cycle
namespace OMA.S_mse_1022617
variable {r L x : ℕ}

def Extends (r L : ℕ) := ∃ t ≤ L, ∃ J, Safe (row (r+t)) J ∧ L+2 ≤ t+J

theorem extend {u : ℕ} (s : Pulse r L u 0 x) (hu : u=0 ∨ u=x) (pos : 0<x) (room : x+3 ≤ L) : Extends r L := by
  induction x using Nat.strong_induction_on generalizing r L u with
  | h x ih =>
    by_cases large : 7 ≤ x
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' large
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 6≤L by omega)
      obtain ⟨t,ht,J,u,e⟩ := ih (a+1) (by omega) (cycle s hu (by omega)) (Or.inr rfl) (by omega) (by omega)
      exact ⟨6+t,by omega,J,by rwa [← Nat.add_assoc],by omega⟩
    have small : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by omega,L+3,gain3 s hu,by omega⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤L by omega)
      have s1 : Pulse (r+1) (d+1) 1 0 2 := by
        rcases hu with rfl|rfl <;> exact change s (by omega) (by decide) (by decide)
      have s2 : Pulse (r+2) (d+0) 0 1 2 := change s1 (by omega) (by decide) (by decide)
      exact ⟨2,by omega,d+2,gain s2,by omega⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 5≤L by omega)
      have s1 : Pulse (r+1) (d+4) 2 0 3 := by
        rcases hu with rfl|rfl <;> exact change s (by omega) (by decide) (by decide)
      have s2 : Pulse (r+2) (d+3) 1 1 3 := change s1 (by omega) (by decide) (by decide)
      have s3 : Pulse (r+3) (d+2) 0 0 2 := change s2 (by omega) (by decide) (by decide)
      have s4 : Pulse (r+4) (d+1) 1 0 2 := change s3 (by omega) (by decide) (by decide)
      have s5 : Pulse (r+5) (d+0) 0 1 2 := change s4 (by omega) (by decide) (by decide)
      exact ⟨5,by omega,d+2,gain s5,by omega⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 4≤L by omega)
      have s1 : Pulse (r+1) (d+3) 3 0 4 := by
        rcases hu with rfl|rfl <;> exact change s (by omega) (by decide) (by decide)
      have s2 : Pulse (r+2) (d+2) 2 1 4 := change s1 (by omega) (by decide) (by decide)
      have s3 : Pulse (r+3) (d+1) 1 2 3 := change s2 (by omega) (by decide) (by decide)
      have s4 : Pulse (r+4) (d+0) 0 1 1 := change s3 (by omega) (by decide) (by decide)
      exact ⟨4,by omega,d+2,gain s4,by omega⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 5≤L by omega)
      have s1 : Pulse (r+1) (d+4) 4 0 5 := by
        rcases hu with rfl|rfl <;> exact change s (by omega) (by decide) (by decide)
      have s2 : Pulse (r+2) (d+3) 3 1 5 := change s1 (by omega) (by decide) (by decide)
      have s3 : Pulse (r+3) (d+2) 2 2 4 := change s2 (by omega) (by decide) (by decide)
      have s4 : Pulse (r+4) (d+1) 1 0 2 := change s3 (by omega) (by decide) (by decide)
      have s5 : Pulse (r+5) (d+0) 0 1 2 := change s4 (by omega) (by decide) (by decide)
      exact ⟨5,by omega,d+2,gain s5,by omega⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 5≤L by omega)
      have s1 : Pulse (r+1) (d+4) 5 0 6 := by
        rcases hu with rfl|rfl <;> exact change s (by omega) (by decide) (by decide)
      have s2 : Pulse (r+2) (d+3) 4 1 6 := change s1 (by omega) (by decide) (by decide)
      have s3 : Pulse (r+3) (d+2) 3 2 5 := change s2 (by omega) (by decide) (by decide)
      have s4 : Pulse (r+4) (d+1) 2 2 3 := change s3 (by omega) (by decide) (by decide)
      have s5 : Pulse (r+5) (d+0) 1 0 1 := change s4 (by omega) (by decide) (by decide)
      exact ⟨5,by omega,d+3,gain3 s5 (Or.inr rfl),by omega⟩

#print axioms extend
end OMA.S_mse_1022617
