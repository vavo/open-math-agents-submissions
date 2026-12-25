import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
namespace Cut
open List
def pick {α : Type*} (w : List α) (S : Finset ℕ) : List α :=
  ((List.range w.length).filter (· ∈ S)).filterMap fun i => w[i]?

/-- `w` is a shuffle square: its positions split into two sets spelling the same word. -/
def IsShuffleSquare {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∃ S : Finset ℕ, pick w S = pick w ((Finset.range w.length) \ S)

abbrev W := List (Fin 2)
inductive Deal : W → W → W → Prop
| nil : Deal [] [] []
| left {l r w} (a) : Deal l r w → Deal (a::l) r (a::w)
| right {l r w} (a) : Deal l r w → Deal l (a::r) (a::w)
variable {l r w u v t : W}
lemma Deal.add (h : Deal l r w) (g : Deal u v t) : Deal (l++u) (r++v) (w++t) := by
  induction h with
  | nil => exact g
  | left a _ ih => exact .left a ih
  | right a _ ih => exact .right a ih
lemma L (w : W) : Deal w [] w := by
  induction w with
  | nil => exact .nil
  | cons a _ ih => exact .left a ih
lemma R (w : W) : Deal [] w w := by
  induction w with
  | nil => exact .nil
  | cons a _ ih => exact .right a ih
noncomputable def sel (w : W) (p : ℕ → Prop) : W := by
  classical
  exact ((List.range w.length).filter (fun i => decide (p i))).filterMap fun i => w[i]?
open Classical in
lemma sels (a : Fin 2) (p : ℕ → Prop) :
    sel (a::w) p = (if p 0 then [a] else []) ++ sel w (fun i => p (i+1)) := by
  classical
  simp [sel, range_succ_eq_map]
  split <;> simp_all <;> rw [filter_map, filterMap_map] <;> rfl
lemma Deal.index (h : Deal l r w) : ∃ p : ℕ → Prop, sel w p = l ∧ sel w (fun i => ¬p i) = r := by
  induction h with
  | nil => exact ⟨fun _ => True, rfl, rfl⟩
  | left a _ ih =>
    obtain ⟨p, hp, hq⟩ := ih
    refine ⟨fun i => Nat.casesOn i True p, ?_⟩
    simp [sels, hp, hq]
  | right a _ ih =>
    obtain ⟨p, hp, hq⟩ := ih
    refine ⟨fun i => Nat.casesOn i False p, ?_⟩
    simp [sels, hp, hq]
lemma Deal.square (h : Deal l l w) : IsShuffleSquare w := by
  classical
  obtain ⟨p, ha, hb⟩ := h.index
  let s := (Finset.range w.length).filter p
  refine ⟨s, ?_⟩
  have he (S : Finset ℕ) (q : ℕ → Prop) (ht : ∀ i < w.length, i ∈ S ↔ q i) :
      pick w S = sel w q := by
    unfold pick sel
    congr 1
    apply List.filter_congr
    intro x hx
    simp [ht _ (List.mem_range.mp hx)]
  rw [he s p (by simp [s]; grind), he _ (fun i => ¬p i) (by simp [s]; grind), ha, hb]

def Good (w : W) := ∃ v, List.IsRotated w v ∧ IsShuffleSquare v
lemma Good.pull (h : Good v) (e : w ~r v) : Good w := by
  obtain ⟨u, hv, hu⟩ := h
  exact ⟨u, e.trans hv, hu⟩
lemma Good.cut (h : Good w) : ∃ a b c : W, w = a ++ b ++ c ∧ ∃ σ : Equiv.Perm (Fin 3),
    IsShuffleSquare (List.ofFn fun i => ![a, b, c] (σ i)).flatten := by
  obtain ⟨t, hr, he⟩ := h
  obtain ⟨k,hk,rfl⟩ := isRotated_iff_mod.mp hr
  refine ⟨w.take k, w.drop k, [], by simp, Equiv.swap 0 1, ?_⟩
  conv at he => arg 1; lhs; rw [← List.take_append_drop k w]
  conv at he => arg 1; rhs; rw [← List.length_take_of_le hk]
  rw [List.rotate_append_length_eq] at he
  have h' : (List.ofFn fun i => ![w.take k,w.drop k,([] : W)] ((Equiv.swap (0 : Fin 3) 1) i)) =
      [w.drop k, w.take k, []] := by simp [List.ofFn_succ, Equiv.swap_apply_def]
  rw [h']; simpa using he

variable {l r w u v t : W} {x y : Fin 2} {a b c d e f : ℕ}
lemma Deal.flip (h : Deal l r w) : Deal r l w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih
lemma Deal.split (h : Deal l r w) (eq : r = u ++ v) :
    ∃ i j p q : W, l = i ++ j ∧ w = p ++ q ∧ Deal i u p ∧ Deal j v q := by
  induction h generalizing u with
  | nil =>
    obtain ⟨rfl, rfl⟩ := append_eq_nil_iff.mp eq.symm
    exact ⟨[],[],[],[],rfl,rfl,.nil,.nil⟩
  | left a _ ih =>
    obtain ⟨i,j,p,q,rfl,rfl,hi,hj⟩ := ih eq
    exact ⟨a::i,j,a::p,q,rfl,rfl,.left a hi,hj⟩
  | @right l r w a h ih =>
    cases u with
    | nil => simp at eq; subst v; exact ⟨[],l,[],a::w,rfl,rfl,.nil,.right a h⟩
    | cons b u =>
      obtain ⟨rfl,he⟩ := List.cons.inj eq
      obtain ⟨i,j,p,q,rfl,rfl,hi,hj⟩ := ih he
      exact ⟨i,j,a::p,q,rfl,rfl,.right a hi,hj⟩

/-- A run holding at least half the copies of a letter permits one cyclic cut. -/
lemma longRun (h : Deal (replicate a x) (replicate b y) w) (hb : Even b)
    (ha : a ≤ c) (hc : Even (c+a)) : Good (replicate c x ++ w) := by
  obtain ⟨n,rfl⟩ := hb
  obtain ⟨i,j,p,q,hij,rfl,hi,hj⟩ := h.split (replicate_add n n y)
  have he : c = (c-a)/2 + (c-a)/2 + a := by rw [Nat.even_iff] at hc; omega
  let k := replicate ((c-a)/2) x
  have hi' : i = replicate i.length x := by
    have h1 := congrArg (take i.length) hij
    simpa [List.take_replicate, Nat.min_eq_left (show i.length ≤ a by
      have := congrArg length hij; simp at this; omega)] using h1.symm
  have hj' : j = replicate j.length x := by
    have h1 := congrArg (drop i.length) hij
    have h2 := congrArg length hij
    simp at h2
    simpa [List.drop_replicate, show a - i.length = j.length by omega] using h1.symm
  have hd : replicate c x = j ++ (k ++ k ++ i) := by
    rw [hi', hj']
    have ht := congrArg length hij
    simp at ht
    unfold k
    rw [← replicate_add, ← replicate_add, ← replicate_add]
    congr 1; omega
  rw [hd, append_assoc]
  refine ⟨_, isRotated_append, ?_⟩
  have hh := (((((L k).add (R k)).add (L i)).add hi.flip).add hj).add (R j)
  apply Deal.square
  simpa only [nil_append, append_nil, append_assoc] using hh

variable {x y : Fin 2} {a b c d e f : ℕ}
/-- Six alternating runs with zero lengths allowed. -/
def runs (x y : Fin 2) (a b c d e f : ℕ) : W :=
  replicate a x ++ (replicate b y ++ (replicate c x ++
    (replicate d y ++ (replicate e x ++ replicate f y))))
lemma turn (h : Good (runs y x b c d e f a)) : Good (runs x y a b c d e f) := by
  unfold runs at *
  apply Good.pull _ isRotated_append
  simpa only [append_assoc] using h

lemma heavy (ha : c + e ≤ a) (hz : Even (a+c+e)) (ho : Even (b+d+f)) :
    Good (runs x y a b c d e f) := by
  apply longRun (a:=c+e) (y:=y) (b:=b+d+f) _ ho ha (by simpa only [Nat.add_assoc] using hz)
  have h := ((((R (replicate b y)).add (L (replicate c x))).add
    (R (replicate d y))).add (L (replicate e x))).add (R (replicate f y))
  simpa only [replicate_add, nil_append, append_nil, append_assoc] using h

/-- A local change of sign in the run differences gives a matching. -/
lemma middle (hz : Even (a+c+e)) (ho : Even (b+d+f)) (hc : e ≤ c) (hd : b ≤ d) :
    Good (runs x y a b c d e f) := by
  by_cases h : e+a ≤ c
  · exact turn (turn (heavy h (by simp only [Nat.even_iff] at *; omega)
      (by simp only [Nat.even_iff] at *; omega)))
  by_cases g : f+b ≤ d
  · exact turn (turn (turn (heavy g (by simp only [Nat.even_iff] at *; omega)
      (by simp only [Nat.even_iff] at *; omega))))
  rw [Nat.even_iff] at hz ho
  obtain ⟨m,hm⟩ : ∃ m, a = (m+m)+(c-e) := ⟨(a+e-c)/2, by omega⟩
  obtain ⟨n,hn⟩ : ∃ n, f = (d-b)+(n+n) := ⟨(f+b-d)/2, by omega⟩
  let A := replicate m x
  let B := replicate (c-e) x
  let C := replicate b y
  let D := replicate e x
  let E := replicate (d-b) y
  let F := replicate n y
  have t := ((((((((((L A).add (R A)).add (L B)).add (L C)).add (R B)).add
    (L D)).add (R C)).add (L E)).add (R D)).add (R E)).add ((L F).add (R F))
  refine ⟨_, IsRotated.refl _, Deal.square (l:= A ++ B ++ C ++ D ++ E ++ F) ?_⟩
  have ec : replicate c x = B ++ D := by unfold B D; rw [← replicate_add, Nat.sub_add_cancel hc]
  have ed : replicate d y = C ++ E := by unfold C E; rw [← replicate_add, Nat.add_sub_of_le hd]
  unfold runs
  rw [hm, hn, ec, ed]
  simpa only [A,B,C,D,E,F,replicate_add, nil_append, append_nil, append_assoc] using t

/-- All even six-run words have a shuffle-square rotation. -/
theorem six (hz : Even (a+c+e)) (ho : Even (b+d+f)) :
    Good (runs x y a b c d e f) := by
  simp only [Nat.even_iff] at hz ho
  have h : (e ≤ c ∧ b ≤ d) ∨ (f ≤ d ∧ c ≤ e) ∨ (a ≤ e ∧ d ≤ f) ∨
      (b ≤ f ∧ e ≤ a) ∨ (c ≤ a ∧ f ≤ b) ∨ (d ≤ b ∧ a ≤ c) := by omega
  rcases h with h|h|h|h|h|h
  · exact middle (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega) h.1 h.2
  · apply turn; exact middle (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega) h.1 h.2
  · apply turn; apply turn; exact middle (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega) h.1 h.2
  · apply turn; apply turn; apply turn; exact middle (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega) h.1 h.2
  · apply turn; apply turn; apply turn; apply turn; exact middle (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega) h.1 h.2
  · apply turn; apply turn; apply turn; apply turn; apply turn; exact middle (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega) h.1 h.2
/-- Specialization to the exact two-cut conclusion, with an empty third piece. -/
theorem sixCut (hne : x ≠ y) (h : ∀ i, Even ((runs x y a b c d e f).count i)) :
    ∃ u v t : W, runs x y a b c d e f = u ++ v ++ t ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![u, v, t] (σ i)).flatten := by
  have hx := h x
  have hy := h y
  simp [runs, count_replicate, hne, Ne.symm hne] at hx hy
  exact (six (by simpa only [Nat.add_assoc] using hx) (by simpa only [Nat.add_assoc] using hy)).cut
#print axioms sixCut

end Cut
