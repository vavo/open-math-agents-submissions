import Phases
open Function OMA.S_mo_404618
namespace OMA.Chase

abbrev Solo := Finset Cell × Ant
def advance (a : Solo) : Solo := (toggle a.1 a.2.position, moveAnt a.1 a.2)

def seed : Solo := ({(-1,0),(0,-1)}, ⟨(0,0),(0,-1)⟩)

def tile (c : Cell) : Prop := -2 ≤ c.1 ∧ c.1 ≤ 0 ∧ -1 ≤ c.2 ∧ c.2 ≤ 0
instance (c : Cell) : Decidable (tile c) := by unfold tile; infer_instance

lemma twelve : (advance^[12] seed).2 = ⟨(-2,-2),(0,-1)⟩ ∧
    ∀ k : Fin 12, tile (advance^[k.val] seed).2.position := by decide +kernel

def Shadow (p : Cell) (s : Configuration) (a : Solo) : Prop :=
  s.first = a.2 ∧ s.second = ⟨p,(0,-1)⟩ ∧
  ∀ c : Cell, c.2 ≤ p.2 → (c ∈ s.black ↔ c ∈ a.1)

def Ready (p : Cell) (a : Solo) : Prop :=
  (∀ c, tile c → (p + c ∈ a.1 ↔ c ∈ seed.1)) ∧
  ∀ k < 12, (advance^[k] a).2.position.2 ≤ p.2 - 2

def Sync (p : Cell) (s : Configuration) (a b : Solo) : Prop :=
  s.first = a.2 ∧ s.second.position = p + b.2.position ∧ s.second.direction = b.2.direction ∧
  (∀ c : Cell, c.2 ≤ p.2 - 2 → (c ∈ s.black ↔ c ∈ a.1)) ∧
  ∀ c, tile c → (p + c ∈ s.black ↔ c ∈ b.1)

lemma sync_next {p : Cell} {s : Configuration} {a b : Solo} (h : Sync p s a b)
    (ha : a.2.position.2 ≤ p.2 - 2) (hb : tile b.2.position) :
    Sync p (step s) (advance a) (advance b) := by
  obtain ⟨e,f,g,r,t⟩ := h
  have low (c : Cell) (hc : c.2 ≤ p.2 - 2) : c ≠ p + b.2.position := by
    intro eq
    rw [eq, Prod.snd_add] at hc
    unfold tile at hb
    omega
  have high (c : Cell) (hc : tile c) : p + c ≠ a.2.position := by
    intro eq
    rw [← eq, Prod.snd_add] at ha
    unfold tile at hc
    omega
  have ht : turn s.black s.second.position s.second.direction =
      turn b.1 b.2.position b.2.direction := by simp only [turn, f, g, t _ hb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [step, advance, e, moveAnt_eq, turn, r _ ha]
  · simp only [step, advance, moveAnt_eq, ht]; rw [f, add_assoc]
  · simp only [step, advance, moveAnt_eq, ht]
  · intro c hc
    simp only [step, advance, e, f, mem_toggle, low _ hc, if_false, r _ hc]
  · intro c hc
    simp only [step, advance, e, f, mem_toggle, high _ hc, if_false, t c hc, add_right_inj]

lemma block {p : Cell} {s : Configuration} {a : Solo} (h : Shadow p s a) (g : Ready p a) :
    Shadow (p + (-2,-2)) (step^[12] s) (advance^[12] a) := by
  have calc12 (n : ℕ) (hn : n ≤ 12) :
      Sync p (step^[n] s) (advance^[n] a) (advance^[n] seed) := by
    induction n with
    | zero =>
      refine ⟨h.1, ?_, ?_, fun c hc => h.2.2 c (by omega), ?_⟩
      · simp [h.2.1, seed, Prod.ext_iff]
      · simp [h.2.1, seed]
      · intro c hc
        exact (h.2.2 _ (by rw [Prod.snd_add]; unfold tile at hc; omega)).trans (g.1 c hc)
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact sync_next (ih (by omega)) (g.2 n hn) (twelve.2 ⟨n, hn⟩)
  obtain ⟨e,f,d,r,_⟩ := calc12 12 le_rfl
  rw [twelve.1] at f d
  refine ⟨e, ?_, fun c hc => r c (by simp only [Prod.snd_add] at hc; omega)⟩
  cases hs : (step^[12] s).second
  rw [hs] at f d
  simp at f d
  simp [f,d]

def drift (p : Cell) (i : ℕ) : Cell := (p.1-2*i, p.2-2*i)

theorem pursuit {p : Cell} {s : Configuration} {a : Solo}
    (h : Shadow p s a) (n : ℕ) (ready : ∀ i < n, Ready (drift p i) (advance^[12*i] a)) :
    Shadow (drift p n) (step^[12*n] s) (advance^[12*n] a) := by
  induction n with
  | zero => simpa [drift] using h
  | succ n ih =>
    have e : drift p (n+1) = drift p n + (-2,-2) := by
      simp only [drift, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> omega
    rw [e, show 12 * (n+1) = 12 + 12*n by omega, iterate_add_apply, iterate_add_apply]
    exact block (ih fun i hi => ready i (by omega)) (ready n (by omega))

def SoloView (p : Cell) (a : Solo) : Configuration := ⟨a.1, a.2, ⟨p,(0,-1)⟩⟩

lemma shadow_window {p o : Cell} {a : Solo} {s : Configuration}
    (h : Shadow p s a) (hy : o.2 + 42 ≤ p.2)
    {i j B : ℕ} (r : Rep2 o i j B (SoloView p a)) : Rep2 o i j B s := by
  refine ⟨?_, h.1.trans r.2.1, h.2.1.trans r.2.2⟩
  intro k hk ku
  exact (h.2.2 _ (by simp only [cell]; omega)).trans (r.1 k hk ku)

theorem from_solo {u v p o : Cell} {t n i j B r : ℕ} {a : Solo}
    (hx : Odd (u.1 - v.1).natAbs) (hy : Even (u.2 - v.2).natAbs)
    (h : Shadow p (step^[t] (initial u v)) a)
    (ready : ∀ k < n, Ready (drift p k) (advance^[12*k] a))
    (low : o.2 + 42 ≤ (drift p n).2)
    (hw : Rep2 o i j B (SoloView (drift p n) (advance^[12*n] a)))
    (hr : run meetB r i j B = true) : Claim u v := by
  have hs := shadow_window (pursuit h n ready) low hw
  rw [← iterate_add_apply] at hs
  exact chase hx hy hs hr

#print axioms from_solo
end OMA.Chase
