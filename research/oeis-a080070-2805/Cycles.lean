import Return
namespace OMA.S_oeis_a080070
open BT

def width : BT → Nat
  | leaf => 0
  | node _ t => width t + 1

def turn : Nat → BT → BT
  | 0, x => x
  | k+1, x => turn k (N x)

def thin (x : BT) := ∀ k, width (turn k x) ≤ 2

theorem shift {t : BT} (h : thin t) : thin (N t) := fun k => h (k+1)

theorem head_forced (a b : BT) (h : thin (node a b)) : a = seqT (wt a) := by
  have e : thin ((N a).fappend (node (N b) leaf)) := shift h
  cases u : N a with
  | leaf => rw [(nz a).mp u]; rfl
  | node c d =>
    rw [u,fappend] at e
    have hd : d = leaf := by
      have f := e 0
      cases d with
      | leaf => rfl
      | node _ y => cases y <;> simp [turn,width,fappend] at f
    subst d
    rw [fappend] at e
    have eq := head_forced c _ e
    have w := nwt a
    rw [u,wt,wt] at w
    apply ni
    rw [← w,Nat.add_zero,ns,u,← eq]
termination_by wt a
decreasing_by
  have w := nwt a
  rw [u,wt] at w
  omega

theorem arrive (k : Nat) (t : BT) (h : thin (node (seqT k) t)) :
    thin (node (seqT (k+wt t)) leaf) := by
  induction k generalizing t with
  | zero =>
    have e : thin (node (N t) leaf) := shift h
    have r := head_forced _ _ e
    rw [nwt] at r
    rw [Nat.zero_add,← r]
    exact e
  | succ k ih =>
    have e := shift h
    rw [Nnode,ns,fappend,fappend] at e
    have a := ih _ e
    rw [wt,wt,nwt] at a
    rwa [show k.succ+wt t = k+(wt t+0+1) by omega]

theorem replay (k j : Nat) (h : thin (node (seqT k) (node (W j) leaf))) :
    thin (node (W (k+j+1)) leaf) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_add]
    exact shift h
  | succ k ih =>
    have e := shift h
    rw [Nnode,ns,fappend,fappend] at e
    rw [show k.succ+j+1 = k+(j+1)+1 by omega]
    exact ih (j+1) e

theorem necessary (n : Nat) (x : BT) (w : wt x = n+1) (h : thin x) : symm n := by
  have a : thin (node (seqT n) leaf) := by
    cases x with
    | leaf => simp [wt] at w
    | node c d =>
      have e := head_forced _ _ h
      rw [wt] at w
      rw [e] at h
      rw [← Nat.succ.inj w]
      exact arrive _ _ h
  have b : thin (node (W n) leaf) := by
    cases n with
    | zero => exact a
    | succ k =>
      have e := shift a
      rw [Nnode,ns,fappend,fappend] at e
      exact replay k 0 e
  have r := head_forced _ _ b
  rw [criterion,(sharp n).2]
  simpa [W] using r

inductive Frame (n : Nat) : BT → Prop where
  | single : Frame n (node (seqT n) leaf)
  | double (i j : Nat) (h : i+j+1=n) : Frame n (node (seqT i) (node (W j) leaf))

theorem closed (n : Nat) (h : symm n) (x : BT) (e : Frame n x) : Frame n (N x) := by
  have hs := (sharp n).2.mp ((criterion n).mp h)
  cases e with
  | single =>
    cases n with
    | zero => exact Frame.single
    | succ k =>
      rw [Nnode,ns,fappend,fappend]
      exact Frame.double k 0 rfl
  | double i j p =>
    cases i with
    | zero =>
      have r : W (j+1) = seqT n := by rw [show j+1=n by omega,hs]
      change Frame n (node (W (j+1)) leaf)
      rw [r]
      exact Frame.single
    | succ k =>
      rw [Nnode,ns,fappend,fappend]
      exact Frame.double k (j+1) (by omega)

theorem classify (n : Nat) : symm n ↔ ∃ x, wt x = n+1 ∧ thin x := by
  refine ⟨fun h => ⟨node (seqT n) leaf,by simp [wt],?_⟩, ?_⟩
  · intro k
    suffices ∀ x, Frame n x → width (turn k x) ≤ 2 from this _ Frame.single
    induction k with
    | zero =>
      intro x e
      cases e <;> simp [turn,width]
    | succ k ih => exact fun x e => ih _ (closed n h x e)
  · rintro ⟨x,w,h⟩
    exact necessary n x w h

#print axioms classify
end OMA.S_oeis_a080070
