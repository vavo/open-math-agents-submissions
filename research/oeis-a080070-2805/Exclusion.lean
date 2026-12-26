import Gap
namespace OMA.S_oeis_a080070
open BT
def reg : BT → Bool → Prop
  | leaf, _ => True
  | node a b, l =>
    (l = true → b ≠ leaf → a ≠ leaf) ∧
    (l = false → b = leaf → a = leaf) ∧ reg a false ∧ reg b true

theorem transfer (t : BT) (l : Bool) (ht : reg t l) (x : BT)
    (hx : reg x true) (hl : x = leaf ↔ l = true) (h0 : t = leaf → reg x false) :
    reg ((N t).fappend x) false := by
  induction t generalizing l x with
  | leaf =>
    change reg x false
    exact h0 rfl
  | node a b ia ib =>
    rw [reg] at ht
    rw [Nnode,assoc,fappend,fappend]
    have hb : reg (N b) false := by
      simpa using ib true ht.2.2.2 leaf (by simp [reg]) (by simp) (by simp [reg])
    by_cases h : a = leaf
    · subst a
      change reg (node (N b) x) false
      rw [reg]
      refine ⟨by simp,fun _ e => (nz b).mpr ?_,hb,hx⟩
      exact Classical.byContradiction (fun hn => ht.1 (hl.mp e) hn rfl)
    · apply ia false ht.2.2.1
      · rw [reg]
        refine ⟨fun _ hn => ?_,by simp,hb,hx⟩
        intro e
        have he := (nz b).mp e
        cases l with
        | true => exact hn (hl.mpr rfl)
        | false => exact h (ht.2.1 rfl he)
      · simp
      · exact fun e => (h e).elim

theorem grow (t : BT) (h : reg t false) : reg ((N t).fappend L) false :=
  transfer t false h L (by simp [L,reg]) (by simp [L]) (by simp [L,reg])

theorem validW (n : Nat) : reg (W n) false := by
  induction n with
  | zero => exact True.intro
  | succ k ih => exact grow _ ih

theorem notOne (p : BT) (hp : reg (p.fappend L) true) : wt p ≠ 1 := by
  intro he
  cases p with
  | leaf => simp [wt] at he
  | node a b =>
    rw [fappend,reg] at hp
    rw [wt] at he
    have ha : a = leaf := by cases a <;> simp [wt] at *
    have hb : b = leaf := by cases b <;> simp [wt] at *
    exact hp.1 rfl (by simp [hb,L,fappend]) ha

theorem miss (t : BT) (ht : reg (t.fappend L) false) : q t + 1 ≠ wt t := by
  match t with
  | leaf => simp [wt,q]
  | node a b =>
    rw [fappend,reg] at ht
    have hb := notOne b ht.2.2.2
    have ha := miss (N a) (grow a ht.2.2.1)
    have h := qbound (N a)
    rw [nwt] at ha h
    rw [wt,q]
    omega
termination_by wt t
decreasing_by simp [wt]; omega

theorem excluded (n : Nat) : gap n + 1 ≠ n := by
  have h := miss (N (W n)) (validW (n+1))
  rw [nwt, W,revwt,twt] at h
  exact h

#print axioms excluded
end OMA.S_oeis_a080070
