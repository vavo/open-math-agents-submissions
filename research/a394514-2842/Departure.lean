import Base
open OMA.S_oeis_a394514 A394514F
namespace Departure

def triple (L : List ℕ) (x y z : ℕ) :=
  L.getD 1 0 = x ∧ L.getD 0 0 = y ∧ OMA.S_oeis_a394514.next L = z

theorem descend {L : List ℕ} {x y z m : ℕ} (h : triple L x y z)
    (hm : 0 < m) (hlt : m < x) (hu : m ∉ L) (hg : 1 < Nat.gcd m y) :
    m ≤ z ∧ z < x := by
  rcases h with ⟨rfl,rfl,rfl⟩
  let P := fun t => 0 < t ∧ t ∉ L ∧ 1 < Nat.gcd t (L.getD 0 0)
  have ht : m ≤ Nat.findGreatest P (L.getD 1 0 - 1) := by
    by_contra! b
    exact Nat.findGreatest_is_greatest b (by omega) ⟨hm,hu,hg⟩
  have hi := Nat.findGreatest_le (P:=P) (L.getD 1 0 - 1)
  have ne : Nat.findGreatest P (L.getD 1 0 - 1) ≠ 0 := by omega
  unfold OMA.S_oeis_a394514.next
  simp only
  rw [if_pos ne]
  exact ⟨ht, lt_of_le_of_lt hi (by omega)⟩

theorem clear {L : List ℕ} {x y z m : ℕ} (h : triple L x y z)
    (hr : x < z) (hm : 0 < m) (hl : m < z) (hg : 1 < Nat.gcd m y)
    (hx : x ∈ L) : m ∈ L := by
  by_contra hu
  have a : x < m := by
    rcases lt_trichotomy x m with h₁|h₁|h₁
    · exact h₁
    · exact False.elim (hu (h₁ ▸ hx))
    · have := descend h hm h₁ hu hg; omega
  rcases h with ⟨rfl,rfl,rfl⟩
  unfold OMA.S_oeis_a394514.next at hr hl
  simp only at hr hl
  split_ifs at hr hl with g
  · have b := Nat.findGreatest_le
      (P := fun n => 0 < n ∧ n ∉ L ∧ 1 < Nat.gcd n (L.getD 0 0)) (L.getD 1 0 - 1)
    omega
  exact (not_le.mpr hl) (Nat.sInf_le ⟨a, hu, hg⟩)
end Departure
#print axioms Departure.clear
