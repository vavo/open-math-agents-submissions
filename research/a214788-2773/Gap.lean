import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
namespace Gap

lemma reflected {A B J : ℕ} (a : 0 < A) (even : Even A) (cop : B.Coprime A) :
    ∃ t < A, 2*J + t*(2*B) ≡ A [MOD 2*A] := by
  let : NeZero A := ⟨a.ne'⟩
  let u := ZMod.unitOfCoprime B cop
  let x : ZMod A := ((A/2 : ℕ) - (J : ZMod A)) * ↑(u⁻¹)
  have h : J + x.val * B ≡ A/2 [MOD A] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime B cop]
    change (J : ZMod A) + (((A/2 : ℕ) : ZMod A) - J) * ↑(u⁻¹) * ↑u = _
    rw [mul_assoc, Units.inv_mul, mul_one]
    ring
  refine ⟨x.val,x.val_lt,?_⟩
  have ht := h.mul_left' 2
  rw [show 2*(A/2) = A by obtain ⟨k,hk⟩ := even; omega,
    show 2*(J+x.val*B)=2*J+x.val*(2*B) by ring] at ht
  exact ht

def Pair (A Q J j : ℕ) : Prop := j + J ≡ A [MOD 2*A] ∧ j ≡ J [MOD Q]

lemma gap {A B J : ℕ} (a : 0 < A) (b : 0 < B) (even : Even A) (cop : B.Coprime A)
    (lo : A*(2*B)<J) (res : J%3=1) (lres : (A*(2*B))%3=1)
    (no : ∀ j, 0<j → j<J → Pair A (2*B) J j → j%3=0) :
    ∃ t < A, 3 ∣ t ∧ J + t*(2*B) ≤ 2*(A*(2*B)) ∧ 2*J+t*(2*B) ≡ A [MOD 2*A] := by
  obtain ⟨t,lt,ht⟩ := reflected (J:=J) a even cop
  let L := A*(2*B)
  let j := J-L+t*(2*B)
  have hl : L<J := lo
  have lj : j<J := by
    have hh : t*(2*B)<L := Nat.mul_lt_mul_of_pos_right lt (by omega)
    unfold j
    omega
  have jp : 0<j := by unfold j; omega
  have pa : L ≡ 0 [MOD 2*A] := Nat.modEq_zero_iff_dvd.mpr ⟨B,by unfold L;ring⟩
  have pb : L ≡ 0 [MOD 2*B] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have pr : Pair A (2*B) J j := by
    constructor
    · apply Nat.ModEq.add_right_cancel pa
      rw [show j+J+L=2*J+t*(2*B) by unfold j;omega, Nat.add_zero]
      exact ht
    · apply Nat.ModEq.add_right_cancel pb
      rw [show j+L=J+t*(2*B) by unfold j; omega, Nat.add_zero]
      have z : t*(2*B) ≡ 0 [MOD 2*B] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      simpa only [Nat.add_zero] using z.add_left J
  have jr := no j jp lj pr
  change L%3=1 at lres
  have td : 3 ∣ t := by
    have h : 3 ∣ t*(2*B) := by rw [Nat.dvd_iff_mod_eq_zero]; unfold j at jr; omega
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · exact h
    · have dl : 3 ∣ L := dvd_mul_of_dvd_right h _
      rw [Nat.dvd_iff_mod_eq_zero] at dl
      omega
  refine ⟨t,lt,td,?_,ht⟩
  change J+t*(2*B) ≤ 2*L
  by_contra! h
  have g : L<j := by unfold j; omega
  have pr' : Pair A (2*B) J (j-L) := by
    constructor
    · have z := Nat.ModEq.sub (show L≤j+J by omega) (Nat.zero_le A) pr.1 pa
      rwa [Nat.sub_zero,show j+J-L=j-L+J by omega] at z
    · simpa using Nat.ModEq.sub g.le (Nat.zero_le J) pr.2 pb
  have r := no (j-L) (by omega) (by omega) pr'
  omega

lemma forced {p q D B J : ℕ} (p0 : 29≤p) (pq : p<q) (D0 : 0<D)
    (be : 2*B+D=q*D) (endpt : J+4=2*p*(q*D)) (even : Even (p+1)) (cop : B.Coprime (p+1))
    (res : J%3=1) (lres : ((p+1)*(2*B))%3=1)
    (no : ∀ j, 0<j → j<J → Pair (p+1) (2*B) J j → j%3=0) :
    2*J ≡ p+1 [MOD 2*(p+1)] := by
  have big : 30*D ≤ q*D := Nat.mul_le_mul_right D (by omega)
  have sm : (p+1)*(2*B) < J := by nlinarith
  have bd : 2*((p+1)*(2*B)) < J+3*(2*B) := by nlinarith
  obtain ⟨t,_,dt,sz,h⟩ := gap (by omega) (by omega) even cop sm res lres no
  have ht : t=0 := by
    by_contra h
    have := Nat.mul_le_mul_right (2*B) (show 3≤t by omega)
    omega
  simpa [ht] using h

#print axioms gap
#print axioms forced
end Gap
