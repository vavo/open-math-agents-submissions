import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Function.Iterate

open Function

namespace OMA.S_mo_404618

abbrev Cell := ℤ × ℤ

structure Ant where
  position : Cell
  direction : Cell
  deriving DecidableEq

structure Configuration where
  black : Finset Cell
  first : Ant
  second : Ant

def toggle (black : Finset Cell) (p : Cell) : Finset Cell :=
  if p ∈ black then black.erase p else insert p black

def moveAnt (black : Finset Cell) (ant : Ant) : Ant :=
  let (dx, dy) := ant.direction
  let (x, y) := ant.position
  let (u, v) := if ant.position ∈ black then (-dy, dx) else (dy, -dx)
  ⟨(x + u, y + v), (u, v)⟩

/-- Both ants turn using the old board and move simultaneously. The parity
hypotheses give opposite checkerboard parities, so they never share a cell. -/
def step (s : Configuration) : Configuration :=
  ⟨toggle (toggle s.black s.first.position) s.second.position,
    moveAnt s.black s.first, moveAnt s.black s.second⟩

def initial (p q : Cell) : Configuration :=
  ⟨∅, ⟨p, (0, 1)⟩, ⟨q, (0, 1)⟩⟩

/-- The board and both ant states return, with the ants interchangeable. -/
def Returns (p q : Cell) (t : ℕ) : Prop :=
  let start := initial p q
  let finish := (step^[t]) start
  finish.black = start.black ∧
    ((finish.first = start.first ∧ finish.second = start.second) ∨
      (finish.first = start.second ∧ finish.second = start.first))

end OMA.S_mo_404618
-- Based on @mjkang-estrella's mo-404618.R1.H2.R1.H1. Only the local window is known.
open Function OMA.S_mo_404618

namespace OMA.Chase

def turn (B : Finset Cell) (c d : Cell) : Cell := if c ∈ B then (-d.2, d.1) else (d.2, -d.1)

lemma moveAnt_eq (B : Finset Cell) (a : Ant) :
    moveAnt B a = ⟨a.position + turn B a.position a.direction, turn B a.position a.direction⟩ := by
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  by_cases h : ((x, y) : Cell) ∈ B <;> simp [moveAnt, turn, h]

lemma mem_toggle (B : Finset Cell) (p c : Cell) :
    c ∈ toggle B p ↔ (if c = p then c ∉ B else c ∈ B) := by
  unfold toggle
  by_cases hp : p ∈ B <;> by_cases hc : c = p <;> simp_all

lemma toggle_toggle (B : Finset Cell) (p : Cell) : toggle (toggle B p) p = B := by
  ext c; simp only [mem_toggle]; split_ifs <;> simp_all

/-- time reversal composed with the exchange of the two ants -/
def G (s : Configuration) : Configuration :=
  ⟨s.black, ⟨s.second.position - s.second.direction, -s.second.direction⟩,
    ⟨s.first.position - s.first.direction, -s.first.direction⟩⟩

/-- phase invariant: at even times both headings are vertical, at odd times horizontal; the
coordinates move accordingly -/
def OddSep (s : Configuration) : Prop :=
  (s.first.position.1 + s.first.position.2 + s.second.position.1 + s.second.position.2) % 2 = 1

def Unit4 (d : Cell) : Prop := d = (0,1) ∨ d = (0,-1) ∨ d = (1,0) ∨ d = (-1,0)

def Valid (s : Configuration) : Prop :=
  OddSep s ∧ Unit4 s.first.direction ∧ Unit4 s.second.direction

lemma unit4_turn {d : Cell} (B : Finset Cell) (c : Cell) (h : Unit4 d) : Unit4 (turn B c d) := by
  unfold turn; rcases h with h | h | h | h <;> subst h <;> split_ifs <;> simp [Unit4]

lemma step_eq (s : Configuration) : step s =
    ⟨toggle (toggle s.black s.first.position) s.second.position,
     ⟨s.first.position + turn s.black s.first.position s.first.direction,
       turn s.black s.first.position s.first.direction⟩,
     ⟨s.second.position + turn s.black s.second.position s.second.direction,
       turn s.black s.second.position s.second.direction⟩⟩ := by
  simp [step, moveAnt_eq]

lemma unit4_sum {d : Cell} (h : Unit4 d) : (d.1 + d.2) % 2 = 1 := by
  rcases h with h | h | h | h <;> subst h <;> decide

lemma valid_step {s : Configuration} (h : Valid s) : Valid (step s) := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [step_eq]
  refine ⟨?_, unit4_turn _ _ h1, unit4_turn _ _ h2⟩
  have e1 := unit4_sum (unit4_turn s.black s.first.position h1)
  have e2 := unit4_sum (unit4_turn s.black s.second.position h2)
  simp only [OddSep, Prod.fst_add, Prod.snd_add] at *
  omega

lemma ne_of_oddSep {s : Configuration} (h : OddSep s) :
    s.first.position ≠ s.second.position := by
  intro e; simp only [OddSep, e] at h; omega

lemma turn_back (B B' : Finset Cell) (c d : Cell) (h : c ∈ B' ↔ c ∉ B) :
    turn B' c (-(turn B c d)) = -d := by
  unfold turn; by_cases hc : c ∈ B <;> simp [h, hc, Prod.ext_iff]

lemma step_G_step {s : Configuration} (h : Valid s) : step (G (step s)) = G s := by
  have hne := ne_of_oddSep h.1
  obtain ⟨B, ⟨c1, d1⟩, ⟨c2, d2⟩⟩ := s
  simp only at hne
  have hB : toggle (toggle (toggle (toggle B c1) c2) c2) c1 = B := by
    rw [toggle_toggle, toggle_toggle]
  have h1 : c1 ∈ toggle (toggle B c1) c2 ↔ c1 ∉ B := by simp [mem_toggle, hne]
  have h2 : c2 ∈ toggle (toggle B c1) c2 ↔ c2 ∉ B := by simp [mem_toggle, hne.symm]
  simp only [step_eq, G, add_sub_cancel_right, turn_back _ _ _ _ h1, turn_back _ _ _ _ h2, hB,
    ← sub_eq_add_neg]

lemma valid_iter {s : Configuration} (h : Valid s) (n : ℕ) : Valid (step^[n] s) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iterate_succ_apply']; exact valid_step ih

lemma iter_G_iter {s : Configuration} (h : Valid s) (n : ℕ) :
    step^[n] (G (step^[n] s)) = G s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply' step n s, step_G_step (valid_iter h n), ih]

/-- the ants stand back to back on a common edge -/
def Meet (s : Configuration) : Prop :=
  s.first.direction = -s.second.direction ∧
    s.first.position = s.second.position - s.second.direction

lemma G_of_meet {s : Configuration} (h : Meet s) : G s = s := by
  obtain ⟨B, ⟨c1, d1⟩, ⟨c2, d2⟩⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  simp [G]

variable {p q : Cell}

lemma valid_initial (hx : Odd (p.1 - q.1).natAbs) (hy : Even (p.2 - q.2).natAbs) :
    Valid (initial p q) := by
  refine ⟨?_, Or.inl rfl, Or.inl rfl⟩
  rw [Int.natAbs_odd, Int.odd_iff] at hx
  rw [Int.natAbs_even, Int.even_iff] at hy
  simp only [OddSep, initial]; omega

/-- force a natural number to a literal; `z` is returned at `0` -/
def frc {α : Type} (n : ℕ) (z : α) (k : ℕ → α) : α := Nat.rec z (fun m _ => k (Nat.succ m)) n

def tb : ℕ := 512 + 261 * 2^20 + 2 * 2^40 + 255 * 2^60

def ent (d : ℕ) : ℕ := Nat.mod (Nat.shiftRight tb (Nat.mul 20 d)) 1048576

def nxt (b a i : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul 4 i)
    (ent (Nat.mod (Nat.add (Nat.add a 1) (Nat.mul 2 (Nat.mod (Nat.shiftRight b i) 2))) 4))) 256

def flip2 (b i j : ℕ) : ℕ :=
  Nat.xor b (Nat.xor (Nat.mod (Nat.add i (Nat.mul 1048576 j)) 18446744073709551616)
    (Nat.xor (Nat.shiftLeft 1 i) (Nat.shiftLeft 1 j)))

def flip1 (b i : ℕ) : ℕ :=
  Nat.xor b (Nat.xor (Nat.mod i 18446744073709551616) (Nat.shiftLeft 1 i))

def chk (i : ℕ) (k : Bool) : Bool :=
  frc (Nat.mod (Nat.mod i 64) 63) false fun _ => frc (Nat.div i 64) false fun _ => frc (Nat.sub 2752 i) false fun _ => k

def run (fin : ℕ → ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun a b B => fin a b B)
    (fun _ ih a b B => frc (Nat.shiftRight B 64) false fun _ =>
      frc (Nat.div a 4) false fun i => frc (Nat.div b 4) false fun j =>
        chk i (chk j (ih (nxt B a i) (nxt B b j) (flip2 B i j)))) n
lemma frc_true {n : ℕ} {k : ℕ → Bool} (h : frc n false k = true) : n ≠ 0 ∧ k n = true := by
  cases n with
  | zero => simp [frc] at h
  | succ n => exact ⟨by omega, h⟩

lemma chk_true {i : ℕ} {k : Bool} (h : chk i k = true) :
    1 ≤ i % 64 ∧ i % 64 ≤ 62 ∧ 64 ≤ i ∧ i < 2752 ∧ k = true := by
  obtain ⟨h1, h2⟩ := frc_true h
  obtain ⟨h3, h4⟩ := frc_true h2
  obtain ⟨h5,h6⟩ := frc_true h4
  change 2752 - i ≠ 0 at h5
  change i % 64 % 63 ≠ 0 at h1
  change i / 64 ≠ 0 at h3
  exact ⟨by omega, by omega, by omega, by omega, h6⟩

/-! ### meaning of packed states -/

def cell (o : Cell) (i : ℕ) : Cell := (o.1 + (i % 64 : ℕ), o.2 + (i / 64 : ℕ))

def dir (d : ℕ) : Cell := if d = 0 then (0,1) else if d = 1 then (1,0) else if d = 2 then (0,-1) else (-1,0)

def pk (o : Cell) (a : ℕ) : Ant := ⟨cell o (a / 4), dir (a % 4)⟩

def Rep (o : Cell) (B : ℕ) (f : Finset Cell) : Prop :=
  ∀ i, 64 ≤ i → i < 2752 → (cell o i ∈ f ↔ B.testBit i = true)

lemma cell_inj (o : Cell) {i j : ℕ} : cell o i = cell o j ↔ i = j := by
  constructor
  · intro h; simp only [cell, Prod.mk.injEq] at h; omega
  · rintro rfl; rfl

lemma ent_eq {d : ℕ} (h : d < 4) :
    ent d = if d = 0 then 512 else if d = 1 then 261 else if d = 2 then 2 else 255 := by
  interval_cases d <;> decide +kernel

lemma move_ent (o : Cell) {i d : ℕ} (hd : d < 4) (h1 : 1 ≤ i % 64) (h2 : i % 64 ≤ 62)
    (h3 : 64 ≤ i) : pk o (4 * i + ent d - 256) = ⟨cell o i + dir d, dir d⟩ := by
  rw [ent_eq hd]
  have key : ∀ a j : ℕ, a / 4 = j → a % 4 = d → cell o j = cell o i + dir d →
      pk o a = ⟨cell o i + dir d, dir d⟩ := by
    rintro a j h1 h2 h3; simp only [pk, h1, h2, h3]
  interval_cases d
  · refine key _ (i + 64) (by simp only [if_true]; omega) (by simp only [if_true]; omega) ?_
    change cell o (i + 64) = cell o i + ((0 : ℤ), (1 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
  · refine key _ (i + 1) (by norm_num; omega) (by norm_num; omega) ?_
    change cell o (i + 1) = cell o i + ((1 : ℤ), (0 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
  · refine key _ (i - 64) (by norm_num; omega) (by norm_num; omega) ?_
    change cell o (i - 64) = cell o i + ((0 : ℤ), (-1 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
  · refine key _ (i - 1) (by norm_num; omega) (by norm_num; omega) ?_
    change cell o (i - 1) = cell o i + ((-1 : ℤ), (0 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega

lemma bit_mod (b i : ℕ) : (b >>> i) % 2 = if b.testBit i = true then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  cases b.testBit i <;> rfl

lemma turn_dir (f : Finset Cell) (c : Cell) (d g : ℕ) (hd : d < 4)
    (hg : g = if c ∈ f then 1 else 0) : turn f c (dir d) = dir ((d + 1 + 2 * g) % 4) := by
  subst hg
  unfold turn
  by_cases h : c ∈ f <;> simp only [h, if_true, if_false] <;> interval_cases d <;> simp [dir]

lemma nxt_pk {o : Cell} {B a : ℕ} {f : Finset Cell} (hr : Rep o B f)
    (h1 : 1 ≤ a / 4 % 64) (h2 : a / 4 % 64 ≤ 62) (h3 : 64 ≤ a / 4) (h4 : a / 4 < 2752) :
    pk o (nxt B a (a / 4)) = moveAnt f (pk o a) := by
  have e : nxt B a (a / 4) =
      4 * (a / 4) + ent ((a + 1 + 2 * ((B >>> (a / 4)) % 2)) % 4) - 256 := rfl
  rw [e, move_ent o (Nat.mod_lt _ (by norm_num)) h1 h2 h3, moveAnt_eq]
  have t := turn_dir f (cell o (a / 4)) (a % 4) ((B >>> (a / 4)) % 2) (Nat.mod_lt _ (by norm_num))
    (by rw [bit_mod]; simp only [hr _ h3 h4])
  have m : (a % 4 + 1 + 2 * ((B >>> (a / 4)) % 2)) % 4 = (a + 1 + 2 * ((B >>> (a / 4)) % 2)) % 4 := by
    omega
  rw [m] at t
  simp only [pk, t]

lemma low_bit (x : ℕ) {k : ℕ} (hk : 64 ≤ k) : (x % 18446744073709551616).testBit k = false := by
  rw [show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, Nat.testBit_mod_two_pow]
  simp; omega

lemma one_bit (i k : ℕ) : (1 <<< i).testBit k = decide (i = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

lemma flip1_rep {o : Cell} {B i : ℕ} {f : Finset Cell} (hr : Rep o B f) (hi : 64 ≤ i) :
    Rep o (flip1 B i) (toggle f (cell o i)) := by
  intro k hk ku
  have e : flip1 B i = B ^^^ ((i % 18446744073709551616) ^^^ (1 <<< i)) := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_xor, low_bit _ hk, one_bit, mem_toggle]
  by_cases h : k = i
  · subst h; simp [hr k hk ku]
  · have h' : cell o k ≠ cell o i := fun e => h ((cell_inj o).1 e)
    simp [h', Ne.symm h, hr k hk ku]
lemma flip2_rep {o : Cell} {B i j : ℕ} {f : Finset Cell} (hr : Rep o B f) (hi : 64 ≤ i)
    (hj : 64 ≤ j) : Rep o (flip2 B i j) (toggle (toggle f (cell o i)) (cell o j)) := by
  have r := flip1_rep (flip1_rep hr hi) hj
  intro k hk ku
  rw [r k hk ku]
  have e : flip2 B i j = B ^^^ (((i + 1048576 * j) % 18446744073709551616) ^^^
    ((1 <<< i) ^^^ (1 <<< j))) := rfl
  have e1 : flip1 (flip1 B i) j = (B ^^^ ((i % 18446744073709551616) ^^^ (1 <<< i))) ^^^
    ((j % 18446744073709551616) ^^^ (1 <<< j)) := rfl
  rw [e, e1]
  simp only [Nat.testBit_xor, low_bit _ hk, Bool.false_xor, Bool.xor_assoc]

def Rep2 (o : Cell) (a b B : ℕ) (s : Configuration) : Prop :=
  Rep o B s.black ∧ s.first = pk o a ∧ s.second = pk o b

lemma step_rep {o : Cell} {a b B : ℕ} {s : Configuration} (h : Rep2 o a b B s)
    (a1 : 1 ≤ a / 4 % 64) (a2 : a / 4 % 64 ≤ 62) (a3 : 64 ≤ a / 4) (a4 : a / 4 < 2752)
    (b1 : 1 ≤ b / 4 % 64) (b2 : b / 4 % 64 ≤ 62) (b3 : 64 ≤ b / 4) (b4 : b / 4 < 2752) :
    Rep2 o (nxt B a (a / 4)) (nxt B b (b / 4)) (flip2 B (a / 4) (b / 4)) (step s) := by
  obtain ⟨hB, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := flip2_rep hB a3 b3
    simpa [step, h1, h2, pk] using this
  · simp only [step, h1]; exact (nxt_pk hB a1 a2 a3 a4).symm
  · simp only [step, h2]; exact (nxt_pk hB b1 b2 b3 b4).symm

lemma run_sound {o : Cell} {fin : ℕ → ℕ → ℕ → Bool} (n : ℕ) :
    ∀ {a b B : ℕ} {s : Configuration}, Rep2 o a b B s → run fin n a b B = true →
      (∃ a' b' B', fin a' b' B' = true ∧ Rep2 o a' b' B' (step^[n] s)) := by
  induction n with
  | zero => intro a b B s h hr; exact ⟨a, b, B, hr, h⟩
  | succ n ih =>
    intro a b B s h hr
    have hr' : (frc (Nat.shiftRight B 64) false fun _ =>
      frc (Nat.div a 4) false fun i => frc (Nat.div b 4) false fun j =>
        chk i (chk j (run fin n (nxt B a i) (nxt B b j) (flip2 B i j)))) = true := hr
    obtain ⟨hne, h2⟩ := frc_true hr'
    obtain ⟨-, h3⟩ := frc_true h2
    obtain ⟨-, h4⟩ := frc_true h3
    obtain ⟨a1, a2, a3, a4, h5⟩ := chk_true h4
    obtain ⟨b1, b2, b3, b4, h6⟩ := chk_true h5
    simpa only [iterate_succ_apply] using ih (step_rep h a1 a2 a3 a4 b1 b2 b3 b4) h6

def Claim (p q : Cell) : Prop := ∃ m : ℕ, step^[m] (initial p q) =
  ⟨∅, ⟨(q.1, q.2 - 1), (0, -1)⟩, ⟨(p.1, p.2 - 1), (0, -1)⟩⟩

def meetB (a b _B : ℕ) : Bool :=
  chk (a / 4) (Nat.beq ((a % 4 + 2) % 4) (b % 4) &&
    Nat.beq ((4 * (a / 4) + ent (b % 4) - 256) / 4) (b / 4))

lemma chase {o p q : Cell} {n t i j B₀ : ℕ}
    (hx : Odd (p.1 - q.1).natAbs) (hy : Even (p.2 - q.2).natAbs)
    (hs : Rep2 o i j B₀ (step^[t] (initial p q))) (hc : run meetB n i j B₀ = true) :
    Claim p q := by
  obtain ⟨a,b,B,h1,h2⟩ := run_sound n hs hc
  rw [← iterate_add_apply] at h2
  obtain ⟨a1, a2, a3, -, h3⟩ := chk_true h1
  rw [Bool.and_eq_true] at h3
  have h4 : (a % 4 + 2) % 4 = b % 4 := Nat.eq_of_beq_eq_true h3.1
  have h5 : (4 * (a / 4) + ent (b % 4) - 256) / 4 = b / 4 := Nat.eq_of_beq_eq_true h3.2
  have hd : dir (a % 4) = -dir (b % 4) := by
    rw [← h4]
    have : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases a % 4 <;> simp [dir]
  have e := congrArg Ant.position (move_ent o (Nat.mod_lt b (by norm_num : 0 < 4)) a1 a2 a3)
  simp only [pk, h5] at e
  have hm : Meet (step^[n+t] (initial p q)) := by
    refine ⟨?_, ?_⟩
    · rw [h2.2.1, h2.2.2]; exact hd
    · rw [h2.2.1, h2.2.2]; simp only [pk, e]; abel
  have hv := valid_initial hx hy
  refine ⟨2 * (n + t), ?_⟩
  rw [two_mul, iterate_add_apply]
  conv_lhs => rw [← G_of_meet hm]
  rw [iter_G_iter hv]
  simp [G, initial, Prod.ext_iff]

#print axioms chase
end OMA.Chase
