import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Slopes

def narrow (a b : ℕ) : Bool :=
  let m := a*(a+240*b)
  0 < a && a^2+b^2 < 1954 && (a%2 == 1 || b%2 == 1) && m.sqrt^2 == m

def allowed : List ℕ :=
  (List.range 45).flatMap fun a =>
    ((List.range 45).filter fun b => narrow a b).map fun b => a^2+b^2

def works (c : ℕ) : Bool :=
  (List.range (Nat.sqrt (27228/c)+1)).any fun t => t != 0 &&
    (List.range 13).any fun x =>
      let m := 27228 - (x^4 + c*t^2)
      x^4+c*t^2 ≤ 27228 && m.sqrt^2 == m

set_option maxHeartbeats 800000 in
lemma finite : allowed.any works = false := by decide +kernel

lemma base {a b x w t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (odd : a%2 = 1 ∨ b%2 = 1)
    (valid : ∃ r : ℕ, a*(a+240*b) = r*r)
    (h : x^4+w^2+(a^2+b^2)*t^2=27228) : 1954 ≤ a^2+b^2 := by
  by_contra! lt
  have la : a < 45 := by nlinarith
  have lb : b < 45 := by nlinarith
  have cp : 0 < a^2+b^2 := by positivity
  have lx : x < 13 := by
    by_contra! ge
    have u : 13^4 ≤ x^4 := Nat.pow_le_pow_left ge _
    omega
  have l : t ≤ Nat.sqrt (27228/(a^2+b^2)) := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le cp, ← sq, mul_comm]
    omega
  obtain ⟨r,hr⟩ := valid
  have H : allowed.any works = true := by
    refine List.any_eq_true.mpr ⟨a^2+b^2,?_,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr la, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr lb,?_⟩,rfl⟩⟩
      simp [narrow,ha,odd,hr,Nat.sqrt_eq,sq]
      simpa only [sq] using lt
    · unfold works
      refine List.any_eq_true.mpr ⟨t,List.mem_range.mpr (by omega),?_⟩
      rw [Bool.and_eq_true]
      refine ⟨by simp [ht.ne'], List.any_eq_true.mpr ⟨x,List.mem_range.mpr lx,?_⟩⟩
      have eq : 27228-(x^4+(a^2+b^2)*t^2)=w*w := by rw [← sq];omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, eq, Nat.sqrt_eq]
      exact ⟨by omega,sq w⟩
  rw [finite] at H
  contradiction

#print axioms base
