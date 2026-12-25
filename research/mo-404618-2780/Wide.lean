import Align
open OMA.S_mo_404618 Function
namespace OMA.Chase.Wide
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 40000

variable (s : ℕ)
def rect (s : ℕ) (c : Cell) : Prop := -80 ≤ c.1 ∧ c.1 ≤ 31+s ∧ -50 ≤ c.2 ∧ c.2 ≤ 64
def right (n : ℕ) : Cell := (111+s+2*n,126+2*n)
def F (n : ℕ) := advance^[104*n] (initA (right s n))
def openState (n : ℕ) := step^[openTime n] (initial (0,0) (right s n))

lemma opening (n : ℕ) :
    Split (fun c => c.2 ≤ 22) (fun c => 22 < c.2) (openState s n) (A n) (F s n) := by
  unfold openState openTime A F initA
  rw [← iterate_add_apply, ← iterate_add_apply]
  refine independent (fun _ a b => not_lt_of_ge a b)
    ⟨rfl,rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩ _ ?_ ?_
  · intro k hk
    by_cases h : k < 14120
    · exact (initial_run (0,0)).2 k h |>.2
    have he := below (init_base (0,0)) (k-14120)
    unfold initA at he
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : 14120 ≤ k)] at he
    exact le_trans he (by decide)
  · intro k hk
    by_cases h : k < 14120
    · exact lt_of_lt_of_le (by simp only [right]; omega) ((initial_run (right s n)).2 k h).1
    have he := lower (init_base (right s n)) (n:=n) (k:=k-14120) (by omega)
    unfold initA at he
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : 14120 ≤ k)] at he
    exact lt_of_lt_of_le (by simp only [tip,right]; omega) he

lemma follower (n : ℕ) : Base ((39:ℤ)+s,75) (F s n) := by
  have h := far_base (init_base (right s n)) n
  rw [show drift (tip (right s n)) n = ((39:ℤ)+s,75) by
    simp only [drift,tip,right,Prod.mk.injEq]; constructor <;> omega] at h
  exact h

lemma top (hs : s ≤ 90) (n i : ℕ) (hi : 18944 ≤ i) (hu : i < 29696) (hl : 45 ≤ i%256) (hx : i%256 ≤ 156+s) :
    Big.cell mOrigin i ∈ (F s n).1 ↔ (canvas s).testBit i = true := by
  obtain ⟨_,r,w⟩ := follower s n
  rw [highMask hs i hi hu hl hx]
  by_cases h : 111+s ≤ i%256 ∧ 85 ≤ i/256
  · let j := (i/256-84)*64+(i%256-(111+s))
    have eq : Big.cell mOrigin i = cell (O ((39:ℤ)+s,75)) j := by
      simp only [Big.cell,mOrigin,cell,O,Prod.mk.injEq,j]
      constructor <;> omega
    rw [eq,r j (by unfold j; omega) (by unfold j; omega)]
    simp [h.1,h.2,j]
  · have ne := w (Big.cell mOrigin i) (by simp only [Big.cell,mOrigin,O]; omega)
      (by simp only [Big.cell,mOrigin,O]; omega)
    exact iff_of_false ne fun e => h ⟨e.1,e.2.1⟩

def model : Solo :=
  (((Finset.range (canvas s + 1)).filter fun i => 256 ≤ i ∧ (canvas s).testBit i = true).image
    (Big.cell mOrigin), Big.pk mOrigin (headAt s))

lemma model_rep : Big.Rep1 mOrigin (headAt s) (canvas s) (model s) := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro i hi
    simp only [model,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Big.cell_inj]
    constructor
    · rintro ⟨j,⟨_,_,h⟩,rfl⟩
      exact h
    · intro h
      refine ⟨i,⟨?_,hi,h⟩,rfl⟩
      by_contra! hu
      have low : (canvas s) < 2^(canvas s + 1) := by exact lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) hu))
      rw [this] at h
      contradiction
  · intro c hc
    simp only [model,Finset.mem_image,Finset.mem_filter] at hc
    obtain ⟨j,⟨_,h,_⟩,he⟩ := hc
    exact ⟨j,h,he.symm⟩

lemma enter (hs : s ≤ 90) (n : ℕ) : Split (fun c => c.2 ≤ -51) (rect s) (openState s n) (A n) (model s) := by
  obtain ⟨a,b,h,l⟩ := opening s n
  refine ⟨a,b.trans ?_,fun c hc => h c (by omega),?_⟩
  · rw [(follower s n).1]
    change pk (O ((39:ℤ)+s,75)) 4990 = Big.pk mOrigin (headAt s)
    simp only [pk,Big.pk,cell,Big.cell,headAt,O,mOrigin,Ant.mk.injEq,Prod.mk.injEq]
    rw [show (106042+4*s)%4 = 2 by omega]
    exact ⟨⟨by omega,by omega⟩,rfl⟩
  · intro c hc
    unfold rect at hc
    let i := ((c.2+51)*256+c.1+125).toNat
    have eq : c = Big.cell mOrigin i := by
      simp only [Big.cell,mOrigin,Prod.ext_iff,i]
      constructor <;> omega
    have lo : 256 ≤ i := by unfold i; omega
    have up : i < 29696 := by unfold i; omega
    by_cases ht : c.2 ≤ 22
    · rw [h _ ht]
      unfold A
      rw [frozen (init_base (0,0)) (104*n) c (by omega),eq,(model_rep s).1.1 i lo,lowMask s i (by unfold i; omega),bottom i lo (by unfold i; omega)]
    · rw [l _ (by omega),eq,(model_rep s).1.1 i lo,top s hs n i (by unfold i; omega) up (by unfold i; omega) (by unfold i; omega)]

#print axioms enter
end OMA.Chase.Wide
