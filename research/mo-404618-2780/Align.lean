import Spread
open OMA.S_mo_404618 Function
namespace OMA.Chase.Wide
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 40000

lemma lowMask (s i : ℕ) (hi : i < 18944) : (canvas s).testBit i = middle.testBit i := by
  unfold canvas
  rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  simp [hi,show ¬i ≥ 18944+s by omega]

lemma clean_edge : ∀ j : Fin 42, (middle >>> ((j.val+74)*256+211)) % 2^45 = 0 := by
  decide +kernel

lemma wrap (k : ℕ) (hl : 18944 ≤ k) (hu : k < 29696) (hx : 211 ≤ k%256) :
    middle.testBit k = false := by
  have h := clean_edge ⟨k/256-74,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 74 ≤ k/256)] at h
  have e := congrArg (fun x : ℕ => x.testBit (k%256-211)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true (by omega : k%256-211 < 45), Bool.true_and,
      show k/256*256+211+(k%256-211) = k by omega] at e
  simpa using e

lemma highMask {s : ℕ} (hs : s ≤ 90) (i : ℕ) (hi : 18944 ≤ i) (hu : i < 29696)
    (hl : 45 ≤ i%256) (hx : i%256 ≤ 156+s) :
    ((canvas s).testBit i = true ↔ 111+s ≤ i%256 ∧ 85 ≤ i/256 ∧
      trail.testBit ((i/256-84)*64+(i%256-(111+s))) = true) := by
  unfold canvas
  rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      decide_eq_false (by omega : ¬ i < 18944),Bool.false_and,Bool.false_or,
      Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : 18944+s ≤ i
  · rw [show 18944+(i-(18944+s)) = i-s by omega, and_iff_right h]
    by_cases fit : s ≤ i%256
    · rw [top_bits (i-s) (by omega) (by omega) (by omega),
        show (i-s)/256 = i/256 by omega, show (i-s)%256 = i%256-s by omega,
        show (111 ≤ i%256-s) = (111+s ≤ i%256) by exact propext (by omega),
        show i%256-s-111 = i%256-(111+s) by omega]
    · rw [wrap (i-s) (by omega) (by omega) (by omega)]
      simp [show ¬111+s ≤ i%256 by omega]
  · simp [h,show ¬85 ≤ i/256 by omega]

#print axioms highMask
end OMA.Chase.Wide
