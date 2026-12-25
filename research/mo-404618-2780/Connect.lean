import Rows
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Image
open OMA.S_mo_404618 Function
namespace OMA.Chase
set_option maxRecDepth 3000
set_option exponentiation.threshold 40000
set_option maxHeartbeats 400000

lemma frozen {a : Solo} (init : Base (-72,-51) a) (k : ℕ) (c : Cell) (hc : -51 < c.2) :
    c ∈ (advance^[k] a).1 ↔ c ∈ a.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ne : c ≠ (advance^[k] a).2.position := by
      have l := below init k
      change (advance^[k] a).2.position.2 ≤ (-51 : ℤ) - 2 at l
      intro e
      rw [← e] at l
      omega
    rw [iterate_succ_apply']
    simp only [advance,mem_toggle,ne,if_false,ih]

lemma bottom (i : ℕ) (hl : 256 ≤ i) (hu : i < 18944) :
    Big.cell mOrigin i ∈ (initA (0,0)).1 ↔ middle.testBit i = true := by
  obtain ⟨B,⟨r,_⟩,e⟩ := (initial_run (0,0)).1
  generalize initA (0,0) = a at r ⊢
  have eq : Big.cell mOrigin i = Big.cell (origin (0,0)) (i + 10752) := by
    simp only [Big.cell,mOrigin,origin,Prod.mk.injEq]
    constructor <;> omega
  have h := congrArg (fun x : ℕ => x.testBit (i-256)) bottom_bits
  rw [← e] at h
  change ((middle >>> 256) % 2^18688).testBit (i-256) =
    (((B >>> 256) >>> 10752) % 2^18688).testBit (i-256) at h
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    decide_eq_true (by omega : i-256 < 18688), Bool.true_and,Bool.true_and,
    show 256+(i-256) = i by omega,
    show 256+(10752+(i-256)) = i + 10752 by omega] at h
  rw [eq,r.1 _ (by omega),h]

lemma top (n i : ℕ) (hi : 18944 ≤ i) (hu : i < 29696) (hx : i%256 ≤ 156) :
    Big.cell mOrigin i ∈ (F n).1 ↔ middle.testBit i = true := by
  obtain ⟨_,r,w⟩ := follower n
  rw [top_bits i hi hu hx]
  by_cases h : 111 ≤ i%256 ∧ 85 ≤ i/256
  · let j := (i/256-84)*64+(i%256-111)
    have eq : Big.cell mOrigin i = cell (O (39,75)) j := by
      simp only [Big.cell,mOrigin,cell,O,Prod.mk.injEq,j]
      constructor <;> omega
    rw [eq,r j (by unfold j; omega) (by unfold j; omega)]
    simp [h.1,h.2,j]
  · have ne := w (Big.cell mOrigin i) (by simp only [Big.cell,mOrigin,O]; omega)
      (by simp only [Big.cell,mOrigin,O]; omega)
    exact iff_of_false ne fun e => h ⟨e.1,e.2.1⟩

def model : Solo :=
  (((Finset.range 32768).filter fun i => 256 ≤ i ∧ middle.testBit i = true).image
    (Big.cell mOrigin), Big.pk mOrigin 106042)

lemma model_rep : Big.Rep1 mOrigin 106042 middle model := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro i hi
    simp only [model,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Big.cell_inj]
    constructor
    · rintro ⟨j,⟨_,_,h⟩,rfl⟩
      exact h
    · intro h
      refine ⟨i,⟨?_,hi,h⟩,rfl⟩
      by_contra! hu
      have low : middle < 2^32768 := by decide +kernel
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) hu))
      rw [this] at h
      contradiction
  · intro c hc
    simp only [model,Finset.mem_image,Finset.mem_filter] at hc
    obtain ⟨j,⟨_,h,_⟩,he⟩ := hc
    exact ⟨j,h,he.symm⟩

lemma enter (n : ℕ) : Split (fun c => c.2 ≤ -51) box (openState n) (A n) model := by
  obtain ⟨a,b,h,l⟩ := opening n
  refine ⟨a,b.trans ?_,fun c hc => h c (by omega),?_⟩
  · rw [(follower n).1]
    rfl
  · intro c hc
    unfold box at hc
    let i := ((c.2+51)*256+c.1+125).toNat
    have eq : c = Big.cell mOrigin i := by
      simp only [Big.cell,mOrigin,Prod.ext_iff,i]
      constructor <;> omega
    have lo : 256 ≤ i := by unfold i; omega
    have up : i < 29696 := by unfold i; omega
    by_cases ht : c.2 ≤ 22
    · rw [h _ ht]
      unfold A
      rw [frozen (init_base (0,0)) (104*n) c (by omega),eq,model_rep.1.1 i lo,bottom i lo (by unfold i; omega)]
    · rw [l _ (by omega),eq,model_rep.1.1 i lo,top n i (by unfold i; omega) up (by unfold i; omega)]
#print axioms enter
end OMA.Chase
