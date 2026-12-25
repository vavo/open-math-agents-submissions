import Highway
open Function OMA.S_mo_404618
namespace OMA.Chase
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def Quick (r : ℕ) : Prop := r < 92 ∧ r % 4 = 2 ∧ r ≠ 2 ∧ r ≠ 46 ∧ r ≠ 78
instance (r : ℕ) : Decidable (Quick r) := by unfold Quick; infer_instance

def dist : ℕ → ℕ
  | 6 => 171
  | 10 => 715
  | 14 => 705
  | 18 => 1685
  | 22 => 707
  | 26 => 709
  | 30 => 475
  | 34 => 179
  | 38 => 173
  | 42 => 159
  | 50 => 159
  | 54 => 199
  | 58 => 159
  | 62 => 159
  | 66 => 155
  | 70 => 171
  | 74 => 147
  | 82 => 139
  | 86 => 183
  | 90 => 185
  | _ => 0

lemma local_cert : ∀ i : Fin 92, Quick i.val →
    run meetB (dist i.val) (sim i.val).1 10966 (sim i.val).2 = true := by decide +kernel

lemma terminal {r : ℕ} (hr : Quick r) {p : Cell} {a : Solo} {s : Configuration}
    (h : Base p a) (u : Shadow p s (advance^[r] a)) : Landing s := by
  have w := charts h r (by have := hr.1; omega)
  refine ⟨O p, (sim r).1, 10966, (sim r).2, dist r, ?_, local_cert ⟨r,hr.1⟩ hr⟩
  refine shadow_window u (by simp [O]) ⟨w.2.1, w.1, ?_⟩
  simp [SoloView, pk, O, cell, dir]

theorem long_chase {u v p : Cell} {t n r : ℕ} {a : Solo}
    (hx : Odd (u.1 - v.1).natAbs) (hy : Even (u.2 - v.2).natAbs)
    (hr : Quick r) (h : Base p a)
    (hs : Shadow p (step^[t] (initial u v)) (advance^[92*n+r] a)) : Claim u v := by
  obtain ⟨o,i,j,B,k,w,hk⟩ := catch_up r (terminal hr) n h hs
  rw [← iterate_add_apply] at w
  exact chase hx hy w hk

#print axioms long_chase
end OMA.Chase
