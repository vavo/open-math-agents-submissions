import Connect
open OMA.S_mo_404618 Function
namespace OMA.Chase
set_option maxHeartbeats 2000000

lemma visit_box {i : ℕ} {b : ℕ} {s : Solo} (h : visits i b = true)
    (z : Big.Rep1 mOrigin i b s) : box s.2.position := by
  simp only [visits,decide_eq_true_eq] at h
  rw [z.2]
  simp only [box,Big.pk,Big.cell,mOrigin]
  omega

lemma cross : (advance^[2190] model).2 = ⟨(-72,-51),(0,-1)⟩ ∧
    ∀ k < 2190, box (advance^[k] model).2.position := by
  obtain ⟨⟨i,b,he,r⟩,w⟩ := Big.run1_sound 2189 model_rep check_mid
  have good (k : ℕ) (h : k < 2190) : box (advance^[k] model).2.position := by
    rcases k.eq_zero_or_pos with rfl|hp
    · exact visit_box (by decide +kernel : visits 106042 middle = true) model_rep
    obtain ⟨j,B,v,z⟩ := w k hp (by omega)
    exact visit_box v z
  refine ⟨?_,good⟩
  have e : Big.nxt b i (i/4) = 214 := Nat.eq_of_beq_eq_true he
  have ok := good 2189 (by omega)
  rw [r.2] at ok
  simp only [box,Big.pk,Big.cell,mOrigin] at ok
  change (advance^[2189+1] model).2 = _
  rw [iterate_succ_apply']
  simp only [advance,r.2]
  rw [← Big.nxt_pk r.1 (by omega) (by omega) (by omega),e]
  rfl

lemma contact (n : ℕ) : Shadow (-72,-51) (step^[2190+openTime n] (initial (0,0) (right n)))
    (advance^[2190+104*n] (initA (0,0))) := by
  have sep (k : ℕ) (_ : k < 2190) : (advance^[k] (A n)).2.position.2 ≤ -51 := by
    unfold A
    rw [← iterate_add_apply]
    exact le_trans (below (init_base (0,0)) _) (by decide)
  obtain ⟨ha,hb,hc,_⟩ := independent
    (fun c (h : c.2 ≤ -51) (l : box c) => by unfold box at l; omega)
    (enter n) 2190 sep cross.2
  rw [iterate_add_apply,iterate_add_apply]
  rw [← show A n = advance^[104*n] (initA (0,0)) from rfl,
      ← show openState n = step^[openTime n] (initial (0,0) (right n)) from rfl]
  exact ⟨ha,hb.trans cross.1,hc⟩

theorem diagonal (n : ℕ) (h : Quick ((2190+104*n)%92)) : Claim (0,0) (right n) := by
  have s := contact n
  rw [show 2190+104*n = 92*((2190+104*n)/92)+(2190+104*n)%92 by omega] at s
  refine long_chase ?_ ?_ h (init_base (0,0)) s
  · rw [Int.natAbs_odd, Int.odd_iff]
    simp only [right]
    omega
  · rw [Int.natAbs_even, Int.even_iff]
    simp only [right]
    omega

#print axioms diagonal
end OMA.Chase
