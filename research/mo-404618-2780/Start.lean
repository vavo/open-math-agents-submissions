import Big
open OMA.S_mo_404618 Function
namespace OMA.Chase
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

def solo (u : Cell) : Solo := (∅,⟨u,(0,1)⟩)
def origin (u : Cell) : Cell := (u.1-125,u.2-93)
def tip (u : Cell) : Cell := (u.1-72,u.2-51)
def initA (u : Cell) : Solo := advance^[14120] (solo u)

lemma initial_run (u : Cell) :
    (∃ B, Big.Rep1 (origin u) 19582 B (initA u) ∧ B >>> 256 = Big.bulk) ∧
    ∀ k < 14120, u.2 - 76 ≤ (advance^[k] (solo u)).2.position.2 ∧
      (advance^[k] (solo u)).2.position.2 ≤ u.2 + 22 := by
  have z : Big.Rep1 (origin u) 95732 0 (solo u) := by
    refine ⟨Big.rep_empty _, ?_⟩
    simp [solo,Big.pk,Big.cell,Big.dir,origin]
  obtain ⟨⟨a,B,h,w⟩,lo⟩ := Big.run1_sound 14120 z Big.first_check
  unfold Big.good at h
  rw [Bool.and_eq_true] at h
  have eq : a = 19582 := Nat.eq_of_beq_eq_true h.1
  subst a
  refine ⟨⟨B,w,Nat.eq_of_beq_eq_true h.2⟩, ?_⟩
  intro k hk
  rcases k.eq_zero_or_pos with rfl|hp
  · simp [solo]
  obtain ⟨i,_,h1,_,he⟩ := lo k hp hk.le
  simp only [Big.broad,decide_eq_true_eq] at h1
  rw [he]
  simp only [Big.pk,Big.cell,origin]
  omega

lemma bulk_mask : ∀ i : Fin 2752, 64 ≤ i.val →
    (Big.bulk.testBit ((i.val / 64 - 1)*256 + i.val % 64) =
      trail.testBit i.val) := by decide +kernel

lemma init_base (u : Cell) : Base (tip u) (initA u) := by
  obtain ⟨B,⟨r,h⟩,e⟩ := (initial_run u).1
  generalize initA u = a at r h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    simp [Big.pk,Big.cell,Big.dir,pk,dir,cell,O,origin,tip,Prod.ext_iff]; omega
  · intro i hi hu
    let j := (i/64)*256+i%64
    have eq : cell (O (tip u)) i = Big.cell (origin u) j := by
      simp only [cell,Big.cell,O,origin,tip,Prod.mk.injEq,j]
      constructor <;> omega
    rw [eq,r.1 j (by unfold j; omega),← bulk_mask ⟨i,hu⟩ hi,← e,Nat.testBit_shiftRight]
    dsimp only
    rw [show 256 + ((i/64-1)*256+i%64) = j by unfold j; omega]
  · intro c _ hn hc
    obtain ⟨i,hi,eq⟩ := r.2 c hc
    rw [eq] at hn
    simp only [Big.cell,origin,O,tip] at hn
    omega

#print axioms init_base
end OMA.Chase
