import Init
local notation "ℕ" => Nat
namespace OMA.S_oeis_a080070

/-- Binary trees. -/
inductive BT
  | leaf : BT
  | node : BT → BT → BT

namespace BT

/-- The Dyck word (parenthesization) of a binary tree; `true` is `1`, `false` is `0`. -/
def word : BT → List Bool
  | leaf => []
  | node l r => true :: word l ++ false :: word r

/-- Reflection of the binary tree (A057163). -/
def mirror : BT → BT
  | leaf => leaf
  | node l r => node (mirror r) (mirror l)

/-- Concatenation of the forests encoded by two binary trees. -/
def fappend : BT → BT → BT
  | leaf, b => b
  | node l r, b => node l (fappend r b)

/-- Reflection as a general tree / forest (A057164). -/
def refl : BT → BT
  | leaf => leaf
  | node l r => fappend (refl r) (node (refl l) leaf)

end BT

/-- The terms of A080068 / A080070 as binary trees: start from the empty tree; each step reflects
as a general tree, plants a new root stem, and reflects the binary tree. -/
def seqT : ℕ → BT
  | 0 => BT.leaf
  | n + 1 => BT.mirror (BT.node (BT.refl (seqT n)) BT.leaf)

open BT
def L := node leaf leaf
def N (t : BT) := t.mirror.refl
def W (n : ℕ) := (seqT n).refl
def visit (n : ℕ) := ∃ a, W n = node leaf a

def wt : BT → ℕ
  | leaf => 0
  | node l r => wt l + wt r + 1

@[simp] theorem appwt (a b : BT) : wt (a.fappend b) = wt a + wt b := by
  induction a <;> simp_all [wt,fappend] <;> omega
@[simp] theorem revwt (a : BT) : wt a.refl = wt a := by
  induction a <;> simp_all [wt,BT.refl] <;> omega
@[simp] theorem mirwt (a : BT) : wt a.mirror = wt a := by
  induction a <;> simp_all [wt,mirror] <;> omega
@[simp] theorem nwt (a : BT) : wt (N a) = wt a := by simp [N]
@[simp] theorem twt (n : ℕ) : wt (seqT n) = n := by
  induction n <;> simp_all [seqT,wt]

theorem Nnode (a b : BT) : N (node a b) = (N a).fappend (node (N b) leaf) := rfl

def q : BT → ℕ
  | leaf => 0
  | node b _ => q (N b) + 1
termination_by t => wt t
decreasing_by simp [wt]; omega

theorem qa (a b : BT) (ha : a ≠ leaf) : q (a.fappend b) = q a := by
  cases a with
  | leaf => contradiction
  | node x y => simp [fappend,q]

theorem qz (a : BT) : q a = 0 ↔ a = leaf := by
  cases a <;> simp [q]

theorem nz (a : BT) : N a = leaf ↔ a = leaf := by
  constructor
  · intro h
    have e := congrArg wt h
    cases a <;> simp [wt] at *
  · rintro rfl; rfl

theorem qbound (t : BT) : q t ≤ wt t := by
  match t with
  | leaf => simp [q,wt]
  | node b p =>
    have h := qbound (N b)
    rw [nwt] at h
    rw [q,wt]
    omega
termination_by wt t
decreasing_by simp [wt]; omega

theorem ws (n : ℕ) : W (n+1) = (N (W n)).fappend L := rfl

theorem qW (n : ℕ) (hn : 0 < n) : q (W (n+1)) = q (N (W n)) := by
  rw [ws,qa]
  intro e
  have h := congrArg wt e
  simp [W,wt] at h
  omega
@[simp] theorem mm (x : BT) : x.mirror.mirror = x := by
  induction x <;> simp_all [mirror]
@[simp] theorem emp (x : BT) : x.fappend leaf = x := by
  induction x <;> simp_all [fappend]
theorem assoc (x y z : BT) : (x.fappend y).fappend z = x.fappend (y.fappend z) := by
  induction x <;> simp_all [fappend]
theorem rev (x y : BT) : (x.fappend y).refl = y.refl.fappend x.refl := by
  induction x <;> simp_all [BT.refl,fappend,assoc]
@[simp] theorem rr (x : BT) : x.refl.refl = x := by
  induction x with
  | leaf => rfl
  | node a b ha hb => rw [BT.refl,rev,BT.refl,ha,hb]; rfl

theorem ni {x y : BT} (h : N x = N y) : x = y := by
  have e := congrArg (fun z : BT => z.refl.mirror) h
  simpa [N] using e

theorem ns (k : ℕ) : N (seqT (k+1)) = node (seqT k) leaf := by
  rw [N,seqT,mm,BT.refl,rr]; rfl

theorem rigid (n : ℕ) (t : BT) (ht : wt t = n) : q t = n ↔ t = N (seqT n) := by
  induction n generalizing t with
  | zero =>
    cases t with
    | leaf => simp [q]; rfl
    | node a b => simp [wt] at ht
  | succ k ih =>
    rw [ns]
    cases t with
    | leaf => simp [wt] at ht
    | node a b =>
      rw [wt] at ht
      rw [q, Nat.succ.injEq, node.injEq]
      constructor
      · intro e
        have h := qbound (N a)
        rw [nwt,e] at h
        have ha : wt (N a) = k := by rw [nwt]; omega
        refine ⟨ni ((ih _ ha).mp e), ?_⟩
        cases b with
        | leaf => rfl
        | node u v => rw [wt] at ht; omega
      · rintro ⟨rfl,rfl⟩
        exact (ih _ (by simp)).mpr rfl

def gap (n : ℕ) := q (N (W n))

theorem countdown (n : ℕ) (hn : 0 < n) :
    (visit n ↔ q (W n) = 1) ∧ (¬ visit n → gap n + 1 = q (W n)) := by
  unfold gap visit
  have h : wt (W n) = n := by simp [W]
  cases e : W n with
  | leaf => rw [e,wt] at h; omega
  | node a b =>
    rw [q,Nnode]
    constructor
    · simp [qz,nz]
    · intro hv
      have ha : a ≠ leaf := by
        rintro rfl
        exact hv ⟨b,rfl⟩
      rw [qa _ _ (fun he => ha ((nz _).mp he))]

theorem first_visit (n : ℕ) (hn : 0 < n) :
    visit (n + gap n) ∧ ∀ i, 0 < i → i < gap n → ¬ visit (n+i) := by
  have aux (d j : ℕ) (hj : 0 < j) (hd : q (W j) = d+1) :
      visit (j+d) ∧ ∀ i, i < d → ¬ visit (j+i) := by
    induction d generalizing j with
    | zero => exact ⟨(countdown j hj).1.mpr hd, fun i hi => by omega⟩
    | succ d ih =>
      have hv : ¬ visit j := fun h => by have := (countdown j hj).1.mp h; omega
      have e := (countdown j hj).2 hv
      have hs : q (W (j+1)) = d+1 := by rw [qW j hj]; change gap j = _; omega
      obtain ⟨a,b⟩ := ih (j+1) (by omega) hs
      refine ⟨by rwa [show j+d.succ = j+1+d by omega], ?_⟩
      rintro (_|i) h
      · exact hv
      · rw [show j+i.succ = j+1+i by omega]
        exact b i (by omega)
  have h : gap n ≠ 0 := by
    intro he
    have e := (nz _).mp ((qz _).mp he)
    have := congrArg wt e
    simp [W,wt] at this
    omega
  obtain ⟨a,b⟩ := aux (gap n-1) (n+1) (by omega)
    (by rw [qW n hn]; change gap n = _; omega)
  refine ⟨by rwa [show n+gap n = n+1+(gap n-1) by omega], ?_⟩
  intro i hi hlt
  rw [show n+i = n+1+(i-1) by omega]
  exact b (i-1) (by omega)

theorem sharp (n : ℕ) : gap n ≤ n ∧ (gap n = n ↔ W n = seqT n) := by
  have h : wt (N (W n)) = n := by simp [W]
  refine ⟨by have e := qbound (N (W n)); unfold gap; omega, ?_⟩
  rw [gap, rigid _ _ h]
  exact ⟨ni,congrArg N⟩
#print axioms first_visit
#print axioms sharp
end OMA.S_oeis_a080070
