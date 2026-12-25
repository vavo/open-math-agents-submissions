import SixRuns

namespace Cut
open List

def Sol (w : W) := ∃ a b c : W, w = a ++ b ++ c ∧ ∃ σ : Equiv.Perm (Fin 3),
    IsShuffleSquare (List.ofFn fun i => ![a, b, c] (σ i)).flatten

variable {x y : Fin 2} {a b c d e f g h : ℕ} {u v w z : W}

lemma acb (hw : IsShuffleSquare (u ++ (w ++ v))) : Sol (u ++ (v ++ w)) := by
  refine ⟨u,v,w, (append_assoc _ _ _).symm, Equiv.swap 1 2, ?_⟩
  have ht : (List.ofFn fun i => ![u,v,w] ((Equiv.swap (1 : Fin 3) 2) i)) = [u,w,v] := by
    simp [List.ofFn_succ, Equiv.swap_apply_def]
  rw [ht]; simpa using hw

lemma bac (hw : IsShuffleSquare (v ++ (u ++ w))) : Sol (u ++ (v ++ w)) := by
  refine ⟨u,v,w, (append_assoc _ _ _).symm, Equiv.swap 0 1, ?_⟩
  have ht : (List.ofFn fun i => ![u,v,w] ((Equiv.swap (0 : Fin 3) 1) i)) = [v,u,w] := by
    simp [List.ofFn_succ, Equiv.swap_apply_def]
  rw [ht]; simpa using hw

lemma cba (hw : IsShuffleSquare (w ++ (v ++ u))) : Sol (u ++ (v ++ w)) := by
  refine ⟨u,v,w, (append_assoc _ _ _).symm, Equiv.swap 0 2, ?_⟩
  have ht : (List.ofFn fun i => ![u,v,w] ((Equiv.swap (0 : Fin 3) 2) i)) = [w,v,u] := by
    simp [List.ofFn_succ, Equiv.swap_apply_def]
  rw [ht]; simpa using hw

lemma caps (hz : Even (a+c)) (ho : Even (b+d)) (ha : c ≤ a) (hd : b ≤ d)
    (ht : Deal (replicate b y) (replicate c x) u) :
    IsShuffleSquare (replicate a x ++ (u ++ replicate d y)) := by
  rw [Nat.even_iff] at hz ho
  obtain ⟨m, hm⟩ : ∃ m, a = m+m+c := ⟨(a-c)/2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, d = b+(n+n) := ⟨(d-b)/2, by omega⟩
  let p := replicate m x
  let q := replicate n y
  have hh := (((((L p).add (R p)).add (L (replicate c x))).add ht).add
    (R (replicate b y))).add ((L q).add (R q))
  rw [hm, hn]
  apply Deal.square
  simpa only [p,q,replicate_add,nil_append,append_nil,append_assoc] using hh

lemma direct (hz : Even (a+c+e)) (ho : Even (b+d+f)) (hc : e ≤ c) (hd : b ≤ d)
    (h : c ≤ e + a) (g : d ≤ f + b) : IsShuffleSquare (runs x y a b c d e f) := by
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
  refine Deal.square (l:= A ++ B ++ C ++ D ++ E ++ F) ?_
  have ec : replicate c x = B ++ D := by unfold B D; rw [← replicate_add, Nat.sub_add_cancel hc]
  have ed : replicate d y = C ++ E := by unfold C E; rw [← replicate_add, Nat.add_sub_of_le hd]
  unfold runs
  rw [hm, hn, ec, ed]
  simpa only [A,B,C,D,E,F,replicate_add, nil_append, append_nil, append_assoc] using t

/-- A loose piece can be attached to either end of any rotation of the rest. -/
def Loose (u w z : W) : Prop := ∀ v, w ~r v →
    (IsShuffleSquare (u ++ v) ∨ IsShuffleSquare (v ++ u)) → Sol z

lemma parts (hw : w ~r v) : ∃ l r : W, w = l ++ r ∧ v = r ++ l := by
  obtain ⟨k, hk, rfl⟩ := isRotated_iff_mod.mp hw
  refine ⟨w.take k, w.drop k, (take_append_drop _ _).symm, ?_⟩
  conv => lhs; lhs; rw [← List.take_append_drop k w]
  conv => lhs; rhs; rw [← List.length_take_of_le hk]
  rw [List.rotate_append_length_eq]

lemma looseLeft (u w : W) : Loose u w (u ++ w) := by
  intro v hr h
  obtain ⟨l,r,rfl,rfl⟩ := parts hr
  rcases h with h|h
  · exact acb h
  · exact cba (by simpa only [append_assoc] using h)

lemma looseRight (u w : W) : Loose u w (w ++ u) := by
  intro v hr h
  obtain ⟨l,r,rfl,rfl⟩ := parts hr
  rw [append_assoc]
  rcases h with h|h
  · exact cba h
  · exact bac (by simpa only [append_assoc] using h)

lemma Loose.move (hu : Loose u w z) (hw : w ~r v) : Loose u v z :=
  fun t ht => hu t (hw.trans ht)

lemma Loose.turn (hu : Loose u (runs x y a b c d e f) z) :
    Loose u (runs y x b c d e f a) z := by
  apply hu.move
  unfold runs
  simpa only [append_assoc] using (isRotated_append (l:=replicate a x)
    (l':=replicate b y ++ (replicate c x ++ (replicate d y ++ (replicate e x ++ replicate f y)))))

lemma Loose.head (hu : Loose (replicate g x) (runs x y a b c d e f) z)
    (hh : IsShuffleSquare (runs x y (g+a) b c d e f)) : Sol z := by
  apply hu _ (IsRotated.refl _)
  left
  simpa only [runs,replicate_add,append_assoc] using hh
lemma Loose.tail (hu : Loose (replicate g y) (runs x y a b c d e f) z)
    (hh : IsShuffleSquare (runs x y a b c d e (f+g))) : Sol z := by
  apply hu _ (IsRotated.refl _)
  right
  simpa only [runs,replicate_add,append_assoc] using hh

lemma spare (hu : Loose (replicate g x) (runs x y a b c d e f) z)
    (hz : Even (a+c+e+g)) (ho : Even (b+d+f))
    (ha : a ≤ c+e+g) (hc : c ≤ a+e+g) (he : e ≤ a+c+g)
    (hb : b ≤ d+f) (hd : d ≤ b+f) (hf : f ≤ b+d) : Sol z := by
  simp only [Nat.even_iff] at hz ho
  have h : (e ≤ c ∧ b ≤ d) ∨ (f ≤ d ∧ c ≤ e) ∨ (a ≤ e ∧ d ≤ f) ∨
      (b ≤ f ∧ e ≤ a) ∨ (c ≤ a ∧ f ≤ b) ∨ (d ≤ b ∧ a ≤ c) := by omega
  rcases h with h|h|h|h|h|h
  · apply hu.head
    apply direct <;> try rw [Nat.even_iff]
    all_goals omega
  · apply hu.turn.tail
    apply direct <;> try rw [Nat.even_iff]
    all_goals omega
  · apply hu.turn.turn.head
    apply direct <;> try rw [Nat.even_iff]
    all_goals omega
  · apply hu.turn.turn.turn.tail
    apply direct <;> try rw [Nat.even_iff]
    all_goals omega
  · apply hu.turn.turn.turn.turn.head
    apply direct <;> try rw [Nat.even_iff]
    all_goals omega
  · apply hu.turn.turn.turn.turn.turn.tail
    apply direct <;> try rw [Nat.even_iff]
    all_goals omega

def eight (x y : Fin 2) (a b c d e f g h : ℕ) : W :=
  replicate a x ++ (replicate b y ++ runs x y c d e f g h)

lemma cycle8 (hn : Good (eight y x b c d e f g h a)) :
    Good (eight x y a b c d e f g h) := by
  unfold eight runs at *
  apply Good.pull _ isRotated_append
  simpa only [append_assoc] using hn

lemma big8 (ha : c+e+g ≤ a) (hz : Even (a+c+e+g)) (ho : Even (b+d+f+h)) :
    Good (eight x y a b c d e f g h) := by
  apply longRun (a:=c+e+g) (y:=y) (b:=b+d+f+h) _ ho ha (by simpa only [Nat.add_assoc] using hz)
  have h1 := ((((((R (replicate b y)).add (L (replicate c x))).add
    (R (replicate d y))).add (L (replicate e x))).add (R (replicate f y))).add
    (L (replicate g x))).add (R (replicate h y))
  simpa only [runs,replicate_add, nil_append, append_nil, append_assoc] using h1

lemma bringFirst : Loose (replicate a x) (runs x y c d e f g (h+b))
    (eight x y a b c d e f g h) := by
  apply (looseLeft _ _).move
  simpa only [runs,replicate_add,append_assoc] using
    (isRotated_append (l:=replicate b y) (l':=runs x y c d e f g h))

lemma bringLast : Loose (replicate h y) (runs y x b c d e f (g+a))
    (eight x y a b c d e f g h) := by
  have hh := looseRight (replicate h y) (replicate a x ++ runs y x b c d e f g)
  have hr := isRotated_append (l:=replicate a x) (l':=runs y x b c d e f g)
  simpa only [eight,runs,replicate_add,append_assoc] using hh.move hr

lemma caps8 (ha : c+e ≤ g+a) (hb : d+f ≤ h+b) (hz : Even (a+c+e+g))
    (ho : Even (b+d+f+h)) : Sol (eight x y a b c d e f g h) := by
  have hm := (((L (replicate c x)).add (R (replicate d y))).add
    (L (replicate e x))).add (R (replicate f y))
  have hs := caps (a:=h+b) (x:=y) (d:=g+a) (y:=x) (b:=c+e) (c:=d+f)
    (by rw [Nat.even_iff] at ho ⊢; omega) (by rw [Nat.even_iff] at hz ⊢; omega)
    hb ha (by simpa only [replicate_add,nil_append,append_nil,append_assoc] using hm :
      Deal (replicate (c+e) x) (replicate (d+f) y)
        (replicate c x ++ (replicate d y ++ (replicate e x ++ replicate f y))))
  have h1 := cba (u:=replicate a x) (v:=runs y x b c d e f g) (w:=replicate h y)
    (by simpa only [runs,replicate_add,append_assoc] using hs)
  simpa only [eight,runs,append_assoc] using h1

/-- Two cuts suffice for eight alternating runs of arbitrary lengths. -/
theorem solve8 (hz : Even (a+c+e+g)) (ho : Even (b+d+f+h)) :
    Sol (eight x y a b c d e f g h) := by
  simp only [Nat.even_iff] at hz ho
  by_cases hb : d+f+h ≤ b
  · apply Good.cut
    apply cycle8
    exact big8 hb (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega)
  by_cases hc : e+g+a ≤ c
  · apply Good.cut
    apply cycle8
    apply cycle8
    exact big8 hc (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega)
  by_cases hd : f+h+b ≤ d
  · apply Good.cut
    apply cycle8
    apply cycle8
    apply cycle8
    exact big8 hd (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega)
  by_cases he : g+a+c ≤ e
  · apply Good.cut
    apply cycle8
    apply cycle8
    apply cycle8
    apply cycle8
    exact big8 he (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega)
  by_cases hf : h+b+d ≤ f
  · apply Good.cut
    apply cycle8
    apply cycle8
    apply cycle8
    apply cycle8
    apply cycle8
    exact big8 hf (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega)
  by_cases hg : a+c+e ≤ g
  · apply Good.cut
    apply cycle8
    apply cycle8
    apply cycle8
    apply cycle8
    apply cycle8
    apply cycle8
    exact big8 hg (by rw [Nat.even_iff]; omega) (by rw [Nat.even_iff]; omega)
  by_cases h1 : h+b ≤ d+f
  · apply spare bringFirst <;> try rw [Nat.even_iff]
    all_goals omega
  by_cases h2 : g+a ≤ c+e
  · apply spare bringLast <;> try rw [Nat.even_iff]
    all_goals omega
  apply caps8 <;> try rw [Nat.even_iff]
  all_goals omega

theorem eightCut (hne : x ≠ y) (hp : ∀ i, Even ((eight x y a b c d e f g h).count i)) :
    ∃ u v t : W, eight x y a b c d e f g h = u ++ v ++ t ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![u, v, t] (σ i)).flatten := by
  have hx := hp x
  have hy := hp y
  simp [eight,runs,count_replicate,hne,Ne.symm hne] at hx hy
  exact solve8 (by simpa only [Nat.add_assoc] using hx) (by simpa only [Nat.add_assoc] using hy)
#print axioms eightCut
end Cut
