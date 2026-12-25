import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
namespace OMA.S_mo_462058

abbrev Vertex := ℕ × ℕ

/-- Each legal unit step occurs once. A boundary vertex has no step through either axis. -/
def neighbors (v : Vertex) : List Vertex :=
  [(v.1 + 1, v.2), (v.1, v.2 + 1)] ++
    (if v.1 = 0 then [] else [(v.1 - 1, v.2)]) ++
    (if v.2 = 0 then [] else [(v.1, v.2 - 1)])

/-- All sums for walks of the specified length from `v` to the corner.
The zero-length walk contributes its single vertex. Each further step prepends one
vertex, so a positive-length walk from the corner counts it at both endpoints. -/
def walkSums (f : Vertex → Bool) : ℕ → Vertex → Multiset ℕ
  | 0, v => if v = (0, 0) then {(f v).toNat} else 0
  | m + 1, v =>
      (((neighbors v) : Multiset Vertex).bind (walkSums f m)).map
        (fun s => (f v).toNat + s)

abbrev Grid := Vertex → Bool

def total (m : Multiset ℕ) : ℤ := (m.map fun k => (2:ℤ)^k).sum
def mass (f : Grid) (n x y : ℕ) := total (walkSums f n (x,y))
def wt (f : Grid) (x y : ℕ) : ℤ := if f (x,y) then 2 else 1
def adj (u : ℕ → ℕ → ℤ) (x y : ℕ) :=
  u (x+1) y + u x (y+1) + (if x = 0 then 0 else u (x-1) y) +
    (if y = 0 then 0 else u x (y-1))

lemma total_add (s t : Multiset ℕ) : total (s+t) = total s + total t := by
  simp [total]
lemma total_shift (a : Bool) (s : Multiset ℕ) :
    total (s.map fun n => a.toNat + n) = (if a then 2 else 1) * total s := by
  induction s using Multiset.induction_on with
  | empty => simp [total]
  | @cons x s ih =>
    unfold total at *
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add, pow_add]
    cases a <;> simp
lemma step (f : Grid) (n x y : ℕ) :
    mass f (n+1) x y = wt f x y * adj (mass f n) x y := by
  unfold mass
  rw [walkSums, total_shift]
  unfold neighbors wt adj
  have con (i : Vertex) (l : List Vertex) :
      ((i :: l : List Vertex) : Multiset Vertex).bind (walkSums f n) =
      walkSums f n i + (l : Multiset Vertex).bind (walkSums f n) :=
    Multiset.cons_bind i (l : Multiset Vertex) (walkSums f n)
  have nil : (([] : List Vertex) : Multiset Vertex).bind (walkSums f n) = 0 := rfl
  simp only
  split_ifs <;> simp only [List.cons_append, List.nil_append, List.append_nil,
    con, nil, add_zero, total_add, add_assoc]

lemma base (f : Grid) (x y : ℕ) : mass f 0 x y =
    if (x,y) = ((0,0) : Vertex) then wt f x y else 0 := by
  unfold mass wt
  rw [walkSums]
  split <;> cases h : f (x,y) <;> simp [total]

def Dom (a b c d : ℤ) := 0 ≤ c ∧ 0 ≤ d ∧ c ≤ a ∧ d ≤ a ∧ c+d ≤ a+b
def Good (f g : Grid) :=
  ∀ x y, y ≤ x → wt f y x ≤ wt f x y ∧
    ((wt f x y = wt g x y ∧ wt f y x = wt g y x) ∨
     (wt f x y = wt g y x ∧ wt f y x = wt g x y))

variable {f g : Grid} {x y n : ℕ}

lemma wt_bound (f : Grid) (x y : ℕ) : 1 ≤ wt f x y ∧ wt f x y ≤ 2 := by
  unfold wt; split <;> omega

lemma wt_dom (hg : Good f g) (h : y ≤ x) {a b c d : ℤ} (hd : Dom a b c d) :
    Dom (wt f x y * a) (wt f y x * b) (wt g x y * c) (wt g y x * d) := by
  have h₀ := hg x y h
  have h₁ := wt_bound f x y
  have h₂ := wt_bound f y x
  unfold Dom at *
  rcases h₀.2 with ⟨hc,hd'⟩|⟨hc,hd'⟩ <;>
    rw [← hc, ← hd'] <;>
    rcases (show wt f x y = 1 ∨ wt f x y = 2 by omega) with ha|ha <;>
    rcases (show wt f y x = 1 ∨ wt f y x = 2 by omega) with hb|hb <;>
    rw [ha,hb] <;> omega

lemma adj_flip (u : ℕ → ℕ → ℤ) (x y : ℕ) :
    adj u y x = adj (fun i j => u j i) x y := by
  simp only [adj]; omega

lemma adj_dom {u v : ℕ → ℕ → ℤ}
    (ih : ∀ i j, j ≤ i → Dom (u i j) (u j i) (v i j) (v j i)) (h : y ≤ x) :
    Dom (adj u x y) (adj u y x) (adj v x y) (adj v y x) := by
  have H : ∀ i j, v i j + v j i ≤ u i j + u j i ∧ 0 ≤ v i j := by
    intro i j
    rcases le_total i j with a|a
    · have := ih j i a; unfold Dom at *; omega
    · have := ih i j a; unfold Dom at *; omega
  rw [adj_flip u x y, adj_flip v x y]
  have e := H (x+1) y
  have b := H x (y+1)
  have c := H (x-1) y
  have d := H x (y-1)
  rcases h.eq_or_lt with he|hl
  · subst y; simp only [Dom,adj]; split_ifs <;> omega
  have e' := ih (x+1) y (by omega)
  have b' := ih x (y+1) (by omega)
  have c' := ih (x-1) y (by omega)
  have d' := ih x (y-1) (by omega)
  unfold Dom at *
  simp only [adj]; split_ifs <;> omega

lemma dominance (hg : Good f g) (n : ℕ) :
    ∀ x y, y ≤ x → Dom (mass f n x y) (mass f n y x) (mass g n x y) (mass g n y x) := by
  induction n with
  | zero =>
    intro x y h
    have := hg x y h
    have := wt_bound g x y
    have := wt_bound g y x
    simp only [base, Prod.mk.injEq, Dom]
    split_ifs <;> omega
  | succ n ih =>
    intro x y h
    simp only [step]
    exact wt_dom hg h (adj_dom ih h)

#print axioms dominance
end OMA.S_mo_462058
