import Start
open OMA.S_mo_404618 Function
namespace OMA.Chase

def Split (X Y : Cell → Prop) (s : Configuration) (a b : Solo) : Prop :=
  s.first = a.2 ∧ s.second = b.2 ∧
  (∀ c, X c → (c ∈ s.black ↔ c ∈ a.1)) ∧ ∀ c, Y c → (c ∈ s.black ↔ c ∈ b.1)

lemma independent {X Y : Cell → Prop} {s : Configuration} {a b : Solo}
    (hd : ∀ c, X c → Y c → False) (hs : Split X Y s a b) (n : ℕ)
    (hA : ∀ k < n, X (advance^[k] a).2.position)
    (hB : ∀ k < n, Y (advance^[k] b).2.position) :
    Split X Y (step^[n] s) (advance^[n] a) (advance^[n] b) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (fun k hk => hA k (by omega)) (fun k hk => hB k (by omega))
    have x := hA n (by omega)
    have y := hB n (by omega)
    simp only [iterate_succ_apply']
    generalize advance^[n] a = v at *
    generalize advance^[n] b = w at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [step,advance,h1,moveAnt_eq,turn,h3 _ x]
    · simp only [step,advance,h2,moveAnt_eq,turn,h4 _ y]
    · intro c hc
      have ne : c ≠ w.2.position := fun e => hd c hc (e ▸ y)
      simp only [step,advance,mem_toggle,h1,h2,ne,if_false,h3 c hc]
    · intro c hc
      have ne : c ≠ v.2.position := fun e => hd c (e ▸ x) hc
      simp only [step,advance,mem_toggle,h1,h2,ne,if_false,h4 c hc]

lemma far_base {p : Cell} {a : Solo} (h : Base p a) (n : ℕ) :
    Base (drift p n) (advance^[104*n] a) := by
  induction n with
  | zero => simpa [drift] using h
  | succ n ih =>
    rw [show 104*(n+1) = 104+104*n by omega, iterate_add_apply,
      show drift p (n+1) = drift (drift p n) 1 by
        simp only [drift,Prod.mk.injEq]; constructor <;> omega]
    exact shifted ih

lemma lower {p : Cell} {a : Solo} (h : Base p a) {k n : ℕ} (hk : k < 104*n) :
    p.2 - 2*n - 41 ≤ (advance^[k] a).2.position.2 := by
  have z := charts (far_base h (k/104)) (k%104) (by omega)
  have u := (safe ⟨k%104,by omega⟩).2.2.1
  rw [← iterate_add_apply, Nat.mod_add_div] at z
  rw [z.1]
  simp only [pk,cell,O,drift]
  omega

def right (n : ℕ) : Cell := (111+2*n,126+2*n)
def openTime (n : ℕ) := 104*n + 14120
def A (n : ℕ) := advance^[104*n] (initA (0,0))
def F (n : ℕ) := advance^[104*n] (initA (right n))
def openState (n : ℕ) := step^[openTime n] (initial (0,0) (right n))

lemma opening (n : ℕ) :
    Split (fun c => c.2 ≤ 22) (fun c => 22 < c.2) (openState n) (A n) (F n) := by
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
    · exact lt_of_lt_of_le (by simp only [right]; omega) ((initial_run (right n)).2 k h).1
    have he := lower (init_base (right n)) (n:=n) (k:=k-14120) (by omega)
    unfold initA at he
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : 14120 ≤ k)] at he
    exact lt_of_lt_of_le (by simp only [tip,right]; omega) he

lemma follower (n : ℕ) : Base (39,75) (F n) := by
  have h := far_base (init_base (right n)) n
  rw [show drift (tip (right n)) n = (39,75) by
    simp only [drift,tip,right,Prod.mk.injEq]; constructor <;> omega] at h
  exact h

#print axioms opening
end OMA.Chase
