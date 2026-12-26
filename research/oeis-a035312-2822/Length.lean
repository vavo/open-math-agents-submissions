import Climb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ} {m H L N V U : ℕ}

lemma Run.raise (h : IsZorach T) (r : Run T m H L N V)
    (bound : ∀ i ≤ V, T i 0 ≤ U)
    (d : ℕ) (hd : 10*U < d*L) :
    Run T m H (21*L/20+1) (N+H+5+d*(H+3)) V := by
  have c := r.cut
  have a := r.away
  refine ⟨by omega,by omega,?_,fun i h₁ h₂ => r.large i (by omega) h₂,
      fun i h₁ h₂ => r.near i (by omega) h₂⟩
  intro i hi hV
  have := bound (i-2) (by omega)
  by_contra! low
  have := climb h r d i hi hV (by omega)
  omega

theorem length_bound {L N : ℕ} (h : IsZorach T) (r : Run T m H L N V)
    (bound : ∀ i ≤ V, T i 0 ≤ U) :
    (V-N)*L ≤ 336*(H+5)*U := by
  by_cases e : N ≥ V
  · rw [Nat.sub_eq_zero_of_le e,zero_mul];omega
  have lo := r.lower V (by omega) le_rfl
  unfold score at lo
  have a := bound V le_rfl
  have b := bound (V-1) (by omega)
  have c := r.cut
  let d := 10*U/L+1
  have dl : 10*U < d*L := by
    unfold d
    have z := (Nat.div_lt_iff_lt_mul (show 0 < L by omega)).mp (Nat.lt_succ_self (10*U/L))
    exact z
  have dh : d*L ≤ 13*U := by
    unfold d
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (10*U) L
    omega
  let M := N+H+5+d*(H+3)
  have tail : (V-M)*(21*L/20+1) ≤ 336*(H+5)*U :=
    length_bound h (r.raise h bound d dl) bound
  have split : V-N ≤ H+5+d*(H+3)+(V-M) := by unfold M;omega
  have left := Nat.mul_le_mul_right L split
  have first := Nat.mul_le_mul_left (H+5) (show L ≤ 3*U by omega)
  have second := Nat.mul_le_mul_left (H+3) dh
  have last := Nat.mul_le_mul_left (V-M) (show 21*L ≤ 20*(21*L/20+1) by omega)
  nlinarith only [left,first,second,tail,last,Nat.zero_le U]
termination_by V-N
decreasing_by omega
#print axioms length_bound
end OMA.S_oeis_a035312
