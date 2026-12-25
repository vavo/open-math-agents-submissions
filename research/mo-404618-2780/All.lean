import Wide
open OMA.S_mo_404618 Function
namespace OMA.Chase.Wide
set_option maxHeartbeats 2000000

lemma visit {s i b : ℕ} {a : Solo} (h : inside s i b = true)
    (z : Big.Rep1 mOrigin i b a) : rect s a.2.position := by
  simp only [inside,decide_eq_true_eq] at h
  rw [z.2]
  simp only [rect,Big.pk,Big.cell,mOrigin]
  omega

lemma pass {s m : ℕ} (cert : Checked s m) :
    (advance^[m+1] (model s)).2 = ⟨(-72,-51),(0,-1)⟩ ∧
    ∀ k < m+1, rect s (advance^[k] (model s)).2.position := by
  have bound := cert.1
  obtain ⟨⟨i,b,he,r⟩,w⟩ := Big.run1_sound m (model_rep s) cert.2.2.2
  have good (k : ℕ) (h : k < m+1) : rect s (advance^[k] (model s)).2.position := by
    rcases k.eq_zero_or_pos with rfl|hp
    · refine visit ?_ (model_rep s)
      unfold inside
      apply decide_eq_true
      unfold headAt
      omega
    obtain ⟨j,B,v,z⟩ := w k hp (by omega)
    exact visit v z
  refine ⟨?_,good⟩
  have e : Big.nxt b i (i/4) = 214 := Nat.eq_of_beq_eq_true he
  have ok := good m (by omega)
  rw [r.2] at ok
  simp only [rect,Big.pk,Big.cell,mOrigin] at ok
  rw [iterate_succ_apply']
  simp only [advance,r.2]
  rw [← Big.nxt_pk r.1 (by omega) (by omega) (by omega),e]
  rfl

lemma contact {s m : ℕ} (cert : Checked s m) (n : ℕ) :
    Shadow (-72,-51) (step^[m+1+openTime n] (initial (0,0) (right s n)))
      (advance^[m+1+104*n] (initA (0,0))) := by
  have sep (k : ℕ) (_ : k < m+1) : (advance^[k] (A n)).2.position.2 ≤ -51 := by
    unfold A
    rw [← iterate_add_apply]
    exact le_trans (below (init_base (0,0)) _) (by decide)
  obtain ⟨ha,hb,hc,_⟩ := independent
    (fun c (h : c.2 ≤ -51) (l : rect s c) => by unfold rect at l; omega)
    (enter s cert.1 n) (m+1) sep (pass cert).2
  rw [iterate_add_apply,iterate_add_apply advance]
  rw [← show A n = advance^[104*n] (initA (0,0)) from rfl,
      ← show openState s n = step^[openTime n] (initial (0,0) (right s n)) from rfl]
  exact ⟨ha,hb.trans (pass cert).1,hc⟩

theorem result {s m : ℕ} (cert : Checked s m) (n : ℕ)
    (hq : Quick ((m+1+104*n)%92))
    (T : ℕ) (hT : IsLeast {t | 0 < t ∧ Returns (0,0) (right s n) t} T) :
    ∃ k : ℕ, T = 4 * (2*k+1) := by
  have even := cert.2.1
  have hx : Odd (((0 : ℤ) - (right s n).1).natAbs) := by
    rw [Int.natAbs_odd,Int.odd_iff]; simp only [right]; omega
  have hy : Even (((0 : ℤ) - (right s n).2).natAbs) := by
    rw [Int.natAbs_even,Int.even_iff]; simp only [right]; omega
  have z := contact cert n
  rw [show m+1+104*n = 92*((m+1+104*n)/92)+(m+1+104*n)%92 by omega] at z
  have := period_of_claim hx hy (long_chase hx hy hq (init_base (0,0)) z) hT
  exact ⟨T / 8,by omega⟩

#print axioms result
end OMA.Chase.Wide
