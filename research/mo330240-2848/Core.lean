import Init

namespace BinaryTrace

abbrev Seq := Nat → Bool
def D (a : Nat) (f : Seq) : Seq := fun i => f (i+a)
def P (f : Seq) : Seq
  | 0 => false
  | i+1 => f i

def U (f : Seq) : Nat → Bool
  | 0 => f 0
  | 1 => false
  | 2 => f 1
  | n+3 => U (D 1 f) (n+1) ^^ U (D 3 f) n
termination_by n => n

def K (f : Seq) := ∀ n, U f n = false

theorem unfoldU (f : Seq) (n : Nat) : U f (n+3) = (U (D 1 f) (n+1) ^^ U (D 3 f) n) := by rw [U]

theorem doubleStep (f : Seq) (n : Nat) :
    U f (n+6) = (U (D 2 f) (n+2) ^^ U (D 6 f) n) := by
  rw [U, U, U]
  change ((U (D 2 f) (n+2) ^^ U (D 4 f) (n+1)) ^^
    (U (D 4 f) (n+1) ^^ U (D 6 f) n)) = _
  simp [← Bool.xor_assoc]

def s (d i : Nat) (f : Seq) : Seq := fun j => f (d*j+i)

theorem sectionD (f : Seq) (i j : Nat) : s 2 i (D (2*j) f) = D j (s 2 i f) := by
  funext x; simp only [s,D]; congr 1; omega

theorem odd (f : Seq) (n : Nat) :
    U f (2*n+3) = U (s 2 3 f) n := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => simp [U, D, s, Bool.xor_comm]
    | k+3 =>
      rw [show 2*(k+3)+3=2*k+3+6 by omega, doubleStep, unfoldU (s 2 3 f) k,
        show 2*k+3+2=2*(k+1)+3 by omega, ih (k+1) (by omega), ih k (by omega)]
      simp only [sectionD f _ 1, sectionD f _ 3]

theorem even (f : Seq) (n : Nat) :
    U f (2*n+2) = (U (s 2 0 f) (n+1) ^^ U (s 2 1 f) n) := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => simp [U, D, s, Bool.xor_comm]
    | k+3 =>
      rw [show 2*(k+3)+2=2*k+2+6 by omega, doubleStep,
        show 2*k+2+2=2*(k+1)+2 by omega, ih (k+1) (by omega), ih k (by omega),
        unfoldU (s 2 0 f) (k+1), unfoldU (s 2 1 f) k]
      simp only [sectionD f _ 1, sectionD f _ 3]
      simp [Bool.xor_left_comm]

theorem shift2 (f : Seq) (i : Nat) :
    U (P (P f)) (i+3) = (U (P f) (i+1) ^^ U (D 1 f) i) := by
  rw [U]
  rfl

theorem joint (f : Seq) (h : K f) (k : K (P f)) (l : K (P (P f))) :
    ∀ j, f j = false := by
  intro j
  induction j generalizing f with
  | zero => simpa [U] using h 0
  | succ n ih =>
    have hd : K (D 1 f) := by
      intro i
      have e := shift2 f i
      rw [k, l, Bool.false_xor] at e
      exact e.symm
    have eq : P (D 1 f) = f := by
      funext i
      cases i with
      | zero => simpa [U, P] using (h 0).symm
      | succ => rfl
    exact ih _ hd (by rw [eq]; exact h) (by rw [eq]; exact k)

theorem nest (f : Seq) (i j : Nat) :
    s 2 i (s 2 j f) = s 4 (2*i+j) f := by
  funext n; simp only [s]; congr 1; omega

theorem at9 (f : Seq) (i : Nat) : U f (4*i+9) = U (s 4 9 f) i := by
  rw [show 4*i+9=2*(2*i+3)+3 by omega, odd, odd, nest]

theorem at7 (f : Seq) (i : Nat) :
    U f (4*i+7) = (U (s 4 3 f) (i+1) ^^ U (s 4 5 f) i) := by
  rw [show 4*i+7=2*(2*i+2)+3 by omega, odd, even, nest, nest]

theorem at6 (f : Seq) (i : Nat) :
    U f (4*i+6) = (U (s 4 6 f) i ^^ (U (s 4 1 f) (i+1) ^^ U (s 4 3 f) i)) := by
  rw [show 4*i+6=2*(2*i+2)+2 by omega, even, odd, even, nest, nest, nest]

theorem at8 (f : Seq) (i : Nat) :
    U f (4*i+8) = ((U (s 4 0 f) (i+2) ^^ U (s 4 2 f) (i+1)) ^^ U (D 1 (s 4 3 f)) i) := by
  rw [show 4*i+8=2*(2*i+3)+2 by omega, even,
    show 2*i+3+1=2*(i+1)+2 by omega, even, odd, nest, nest, nest]
  have he : s 4 7 f = D 1 (s 4 3 f) := by
    funext n; simp only [D,s]; congr 1
  rw [show 2*3+1=7 by decide,he]

theorem initialZeros {f : Seq} (h : K f) : f 0 = false ∧ f 1 = false ∧
    f 2 = false ∧ f 3 = false ∧ f 5 = false := by
  have a := h 0
  have b := h 2
  have c := h 4
  have d := h 3
  have e := h 7
  simp [U, D] at a b c d e
  exact ⟨a,b,by simpa [d] using c,d,by simpa [d] using e⟩

theorem slide {f : Seq} {j : Nat} (h : f j = false) :
    s 4 j f = P (s 4 (j+4) f) := by
  funext i
  cases i with
  | zero => simpa [s,P] using h
  | succ k => rw [P]; simp only [s]; congr 1; omega

def Lift (a b c : Seq) : Prop :=
  K b ∧ K c ∧ ¬ K a ∧ a 0 = false ∧
  ∀ i, U a (i+2) = (U (P c) (i+1) ^^ U (D 1 b) i)

def nil : Seq := fun _ => false
theorem knil : K nil := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 | 1 | 2 => simp [U,nil]
    | j+3 =>
      rw [U, show D 1 nil = nil by rfl, show D 3 nil = nil by rfl,
          ih (j+1) (by omega), ih j (by omega)]
      rfl

theorem xEq {x y : Bool} (h : (x ^^ y) = false) : x = y := by
  cases x <;> cases y <;> simp_all

theorem xTriple {x y z : Bool} (h : ((x ^^ y) ^^ z) = false) : x = (y ^^ z) := by
  rw [Bool.xor_assoc] at h
  exact xEq h

theorem reduce (no : ¬ ∃ a b c, Lift a b c) {f : Seq} (h : K f) :
    K (s 4 0 f) ∧ K (s 4 3 f) ∧ K (s 4 6 f) ∧ K (s 4 9 f) := by
  obtain ⟨h0,h1,h2,h3,h5⟩ := initialZeros h
  have hd : K (s 4 9 f) := fun i => by rw [← at9]; exact h _
  have hb (i : Nat) : U (s 4 3 f) (i+1) = U (P (s 4 9 f)) i := by
    have e := h (4*i+7)
    rw [at7,slide h5] at e
    exact xEq e
  have kb : K (s 4 3 f) := by
    apply Classical.byContradiction
    intro k
    apply no
    refine ⟨s 4 3 f,nil,s 4 9 f,knil,hd,k,h3,?_⟩
    intro i
    rw [hb (i+1), show D 1 nil = nil by rfl, knil, Bool.xor_false]
  have kc : K (s 4 6 f) := by
    apply Classical.byContradiction
    intro k
    apply no
    have cc (i : Nat) : U (s 4 6 f) i = U (P (P (s 4 9 f))) (i+1) := by
      have e := h (4*i+6)
      rw [at6,slide h1,slide h5,kb,Bool.xor_false] at e
      exact xEq e
    refine ⟨s 4 6 f,s 4 9 f,nil,hd,knil,k,?_,?_⟩
    · simpa [U] using cc 0
    · intro i
      rw [cc, shift2, ← hb, kb, show P nil = nil by funext j; cases j <;> rfl, knil]
  refine ⟨?_,kb,kc,hd⟩
  apply Classical.byContradiction
  intro k
  apply no
  refine ⟨s 4 0 f,s 4 3 f,s 4 6 f,kb,kc,k,h0,?_⟩
  intro i
  have e := h (4*i+8)
  rw [at8,slide h2] at e
  exact xTriple e

theorem absent (no : ¬ ∃ a b c, Lift a b c) {f : Seq} (h : K f) (n : Nat) :
    f n = false := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    obtain ⟨ha,hb,hc,hd⟩ := reduce no h
    obtain ⟨h0,h1,h2,_,h5⟩ := initialZeros h
    have q : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 ∨
        (∃ j, j < n ∧ n = 4*j) ∨ (∃ j, j < n ∧ n = 4*j+3) ∨
        (∃ j, j < n ∧ n = 4*j+6) ∨ (∃ j, j < n ∧ n = 4*j+9) := by
      by_cases h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5
      · rcases h with h|h|h|h <;> simp [h]
      right; right; right; right
      by_cases w : n % 4 = 0
      · exact Or.inl ⟨n/4,by omega,by omega⟩
      right
      by_cases t : n % 4 = 3
      · exact Or.inl ⟨n/4,by omega,by omega⟩
      right
      by_cases v : n % 4 = 2
      · exact Or.inl ⟨n/4-1,by omega,by omega⟩
      exact Or.inr ⟨n/4-2,by omega,by omega⟩
    rcases q with rfl|rfl|rfl|rfl|⟨j,t,rfl⟩|⟨j,t,rfl⟩|⟨j,t,rfl⟩|⟨j,t,rfl⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h5
    · exact ih j t ha
    · exact ih j t hb
    · exact ih j t hc
    · exact ih j t hd

def join (a b c : Seq) (n : Nat) : Bool :=
  if n%4=0 then a (n/4)
  else if n%4=3 then b (n/4)
  else if n%4=2 ∧ 6 ≤ n then c (n/4-1)
  else false

theorem recover {a b c : Seq} (l : Lift a b c) : K (join a b c) := by
  obtain ⟨hb,hc,_,h0,eq⟩ := l
  have ea : s 4 0 (join a b c) = a := by
    funext n; simp [s,join]
  have eb : s 4 3 (join a b c) = b := by
    funext n; simp [s,join, Nat.add_mod]; congr 1; omega
  have ec : s 4 6 (join a b c) = c := by
    funext n; simp [s,join,Nat.add_mod]; congr 1; omega
  have ez (i : Nat) (r : i%4=1) : s 4 i (join a b c) = nil := by
    funext n; simp [s,join,Nat.add_mod,r,nil]
  intro n
  have h3 := (initialZeros hb).1
  by_cases small : n < 6
  · match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [U,D,join,h0,h3]
  have q : (∃ j, n=4*j+6) ∨ (∃ j, n=4*j+7) ∨ (∃ j, n=4*j+8) ∨ (∃ j, n=4*j+9) := by
    by_cases v : n%4 = 2
    · exact Or.inl ⟨n/4-1,by omega⟩
    right
    by_cases w : n%4 = 3
    · exact Or.inl ⟨n/4-1,by omega⟩
    right
    by_cases t : n%4 = 0
    · exact Or.inl ⟨n/4-2,by omega⟩
    exact Or.inr ⟨n/4-2,by omega⟩
  rcases q with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [at6,ec,ez 1 (by decide),eb,knil,hb,hc]; rfl
  · rw [at7,eb,ez 5 (by decide),hb,knil]; rfl
  · rw [at8,ea,eb,slide (f:=join a b c) (j:=2) (by rfl),ec,eq]
    cases U (P c) (j+1) <;> cases U (D 1 b) j <;> rfl
  · rw [at9,ez 9 (by decide),knil]

theorem criterion : (∃ f : Seq, K f ∧ f ≠ nil) ↔ ∃ a b c, Lift a b c := by
  constructor
  · rintro ⟨f,h,ne⟩
    exact Classical.byContradiction fun no => ne (funext (absent no h))
  · rintro ⟨a,b,c,h⟩
    refine ⟨_,recover h,?_⟩
    intro e
    have ea : a = nil := by
      funext i
      have t := congrFun e (4*i)
      simpa [join,nil] using t
    exact h.2.2.1 (ea.symm ▸ knil)
#print axioms criterion
end BinaryTrace
