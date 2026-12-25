import Pursuit
open Function OMA.S_mo_404618
namespace OMA.Chase
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

-- Fixed 64 by 42 window, with blank space to its left and below.
def Chart (o : Cell) (i B : ℕ) (a : Solo) : Prop :=
  a.2 = pk o i ∧ Rep o B a.1 ∧
  ∀ c : Cell, c.2 ≤ o.2 + 42 → (c.1 < o.1 ∨ c.2 ≤ o.2) → c ∉ a.1

def O (p : Cell) : Cell := (p.1 - 53, p.2 - 42)
def trail : ℕ := 0x191c0000000000000a720000000000000647000000000000029c8000000000000191c0000000000000a720000000000000647000000000000029c8000000000000191c0000000000000a720000000000000647000000000000029c8000000000000191c0000000000000a720000000000000647000000000000029c8000000000000191c0000000000000a72000000000000065f00000000000002a700000000000001a200000000000000b20000000000000071000000000000002d0000000000000006000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def Base (p : Cell) (a : Solo) : Prop := Chart (O p) 4990 trail a

def sim (n : ℕ) : ℕ × ℕ :=
  Nat.rec (4990, trail) (fun _ x =>
    (nxt x.2 x.1 (x.1 / 4), flip1 x.2 (x.1 / 4))) n

lemma safe : ∀ k : Fin 104, let i := (sim k.val).1 / 4
    1 ≤ i % 64 ∧ i % 64 ≤ 62 ∧ 64 ≤ i ∧ i < 2624 := by decide +kernel

lemma charts {p : Cell} {a : Solo} (ha : Base p a) (n : ℕ) (hn : n ≤ 104) :
    Chart (O p) (sim n).1 (sim n).2 (advance^[n] a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨e,r,w⟩ := ih (by omega)
    have h : let i := (sim n).1 / 4
             1 ≤ i % 64 ∧ i % 64 ≤ 62 ∧ 64 ≤ i ∧ i < 2624 := safe ⟨n,hn⟩
    dsimp only at h
    rw [iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · simp only [advance,e]
      exact (nxt_pk r h.1 h.2.1 h.2.2.1 (by omega)).symm
    · simp only [advance,e,pk]
      exact flip1_rep r h.2.2.1
    · intro c hc he
      have ne : c ≠ cell (O p) ((sim n).1 / 4) := by
        intro eq
        rw [eq] at he
        simp only [cell] at he
        omega
      simp only [advance,e,pk,mem_toggle,ne,if_false]
      exact w c hc he

lemma check_shift : ∀ i : Fin 2752, 64 ≤ i.val →
    (trail.testBit i.val = true ↔ 2 ≤ i.val % 64 ∧ 192 ≤ i.val ∧
    (sim 104).2.testBit (i.val - 130) = true) := by decide +kernel

lemma shifted {p : Cell} {a : Solo} (h : Base p a) :
    Base (drift p 1) (advance^[104] a) := by
  obtain ⟨e,r,w⟩ := charts h 104 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, show (sim 104).1 = 4470 by decide +kernel]
    simp [pk, O, drift, cell, Ant.mk.injEq, Prod.ext_iff]; omega
  · intro i hi hu
    rw [show trail.testBit i = true ↔ _ from check_shift ⟨i,hu⟩ hi]
    by_cases ht : 2 ≤ i % 64 ∧ 192 ≤ i
    · have eq : cell (O (drift p 1)) i = cell (O p) (i-130) := by
        simp only [cell, O, drift, Prod.mk.injEq]
        constructor <;> omega
      rw [eq, r _ (by omega) (by omega)]
      simp [ht.1,ht.2]
    · have z := w (cell (O (drift p 1)) i)
        (by simp only [cell,O,drift]; omega)
        (by simp only [cell,O,drift]; omega)
      exact iff_of_false z fun he => ht ⟨he.1,he.2.1⟩
  · intro c hc he
    apply w c <;> simp only [O,drift] at * <;> omega

lemma below {p : Cell} {a : Solo} (h : Base p a) (n : ℕ) :
    (advance^[n] a).2.position.2 ≤ p.2 - 2 := by
  induction n using Nat.strong_induction_on generalizing p a with
  | h n ih =>
    by_cases hn : n < 104
    · rw [(charts h n hn.le).1]
      have hn' : (sim n).1 / 4 < 2624 := (safe ⟨n,hn⟩).2.2.2
      simp only [pk,cell,O]
      omega
    · have t := ih (n-104) (by omega) (shifted h)
      rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : 104 ≤ n)] at t
      simp only [drift] at t
      omega

lemma tile_zero {p : Cell} {a : Solo} (h : Base p a) {c : Cell} (hc : tile c) :
    p + c ∈ a.1 ↔ c ∈ seed.1 := by
  let i := ((c.2+42)*64+c.1+53).toNat
  have e : p + c = cell (O p) i := by
    simp only [O,cell,Prod.ext_iff,Prod.fst_add,Prod.snd_add,i]
    unfold tile at hc
    constructor <;> omega
  rw [e,h.2.1 _ (by unfold tile at hc; dsimp [i]; omega) (by unfold tile at hc; dsimp [i]; omega)]
  obtain ⟨x,y⟩ := c
  simp only [tile] at hc
  dsimp only [i]
  obtain ⟨lx,ux,ly,uy⟩ := hc
  interval_cases x <;> interval_cases y <;> decide +kernel

lemma cleared {p : Cell} {a : Solo} (h : Base p a) (n : ℕ) :
    Ready p (advance^[n] a) := by
  refine ⟨?_, fun k _ => ?_⟩
  · intro c hc
    induction n with
    | zero => exact tile_zero h hc
    | succ n ih =>
      have ne : p + c ≠ (advance^[n] a).2.position := by
        have l := below h n
        intro e
        rw [← e, Prod.snd_add] at l
        unfold tile at hc
        omega
      rw [iterate_succ_apply']
      simp only [advance, mem_toggle, ne, if_false, ih]
  · rw [← iterate_add_apply]
    exact below h _

def Landing (s : Configuration) : Prop :=
  ∃ o i j B r, Rep2 o i j B s ∧ run meetB r i j B = true

theorem catch_up (r : ℕ)
    (endgame : ∀ {p : Cell} {a : Solo} {s : Configuration},
      Base p a → Shadow p s (advance^[r] a) → Landing s)
    {p : Cell} {a : Solo} {s : Configuration} (n : ℕ)
    (h : Base p a) (start : Shadow p s (advance^[92*n+r] a)) :
    Landing (step^[12*n] s) := by
  induction n generalizing p s a with
  | zero => simpa using endgame h (s := s) (by simpa using start)
  | succ n ih =>
    have u := block start (cleared h _)
    rw [← iterate_add_apply, show 12 + (92*(n+1)+r) = 92*n+r+104 by omega,
        iterate_add_apply] at u
    rw [Nat.mul_succ, iterate_add_apply]
    exact ih (shifted h) u

#print axioms catch_up
end OMA.Chase
