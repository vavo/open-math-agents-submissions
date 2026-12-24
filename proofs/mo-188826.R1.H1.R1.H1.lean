import OMAReductions.R_mo_188826_R1_H1_R1

-- Credit: @vavo

private def valid (t : ℕ) : Bool :=
  let n := 2*t
  let p := 2*n*(n+1)+1
  decide ((1 <<< t) % p ≠ (2*n+1)^(t%4) % p ∨ t = 145 ∨ t = 215 ∨ t = 16320)

private theorem fourth (n : ℕ) :
    (2*(n : ZMod (2*n*(n+1)+1))+1)^4 = 1 := by
  have hz : 2*(n : ZMod (2*n*(n+1)+1))*(n+1)+1 = 0 := by
    have h := ZMod.natCast_self (2*n*(n+1)+1)
    push_cast at h
    exact h
  have hs : (2*(n : ZMod (2*n*(n+1)+1))+1)^2 = -1 := by
    calc
      _ = 2 * (2*(n : ZMod (2*n*(n+1)+1))*(n+1)+1)-1 := by ring
      _ = -1 := by rw [hz]; ring
  rw [show 4 = 2*2 by rfl, pow_mul, hs]
  ring

private theorem reduce_exp {R : Type} [Monoid R] (x : R) (hx : x^4 = 1) (t : ℕ) :
    x^t = x^(t%4) := by
  calc
    _ = x^(t%4 + 4*(t/4)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,hx,one_pow,mul_one]

private theorem chunk (b s : ℕ) (h : (List.range s).all (fun i => valid (b+i)) = true) :
    ∀ t : ℕ, b ≤ t → t < b+s → valid t = true := by
  intro t lo hi
  simpa [Nat.add_sub_of_le lo] using
    List.all_eq_true.mp h (t-b) (List.mem_range.mpr (by omega))

private theorem result (t : ℕ) (hv : valid t = true)
    (h : (2 : ZMod (2*(2*t)*(2*t+1)+1))^t = (2*↑(2*t : ℕ)+1)^t) :
    t = 145 ∨ t = 215 ∨ t = 16320 := by
  let n := 2*t
  let p := 2*n*(n+1)+1
  have he : (((1 <<< t : ℕ) : ZMod p)) = ↑((2*n+1)^(t%4) : ℕ) := by
    rw [Nat.shiftLeft_eq,one_mul]
    push_cast
    rw [h]
    exact reduce_exp _ (fourth n) t
  have he' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp he
  unfold valid at hv
  exact (of_decide_eq_true hv).resolve_left (not_not.mpr he')

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 100).all (fun j =>
    (List.range 1000).all (fun i => valid (1+1000*j+i))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_188826_R1_H1_R1.H1 := by
  intro t lo hi n p h
  refine result t ?_ h
  have hj := List.all_eq_true.mp checked ((t-1)/1000) (List.mem_range.mpr (by omega))
  exact chunk (1+1000*((t-1)/1000)) 1000 hj t (by omega) (by omega)
