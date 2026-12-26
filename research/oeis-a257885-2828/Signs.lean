import Density
open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1
namespace Signed
variable (a d : ℤ)
noncomputable def time (v : ℤ) := Function.invFun (x a d) v
noncomputable def follow (v : ℤ) := x a d (time a d v + 1)

lemma at_time (ha : 0 ≤ a) {v} (hv : 0 < v) : x a d (time a d v) = v :=
  Function.invFun_eq (positive_vertex_hit a d v ha hv)

lemma diff_time (ha : 0 ≤ a) {v} (hv : 0 < v) :
    y a d (time a d v + 1) = follow a d v - v := by
  rw [difference_eq, at_time a d ha hv];rfl

lemma late (ha : 0 ≤ a) (m : ℤ) : ∃ N, ∀ n : ℕ, N < n → m < x a d n := by
  obtain ⟨N,hN⟩ := ((Set.finite_Icc (0:ℤ) m).preimage (x_injective a d).injOn).bddAbove
  exact ⟨N, fun n hn => lt_of_not_ge fun h => hn.not_ge (hN (show x a d n ∈ Set.Icc 0 m
    from ⟨x_nonneg a d ha n,h⟩))⟩

lemma climbs (ha : 0 ≤ a) :
    {z | ∃ v, 0 < v ∧ v < follow a d v ∧ follow a d v = z}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨N,hN⟩ := late a d ha (max 0 m)
  have ex : ∃ n, N < n ∧ x a d n < x a d (n+1) := by
    by_contra! bad
    have b (i : ℕ) : x a d (N+1+i) ≤ x a d (N+1) - i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := bad (N+1+i) (by omega)
        have g := (x_injective a d).ne (Nat.ne_of_lt (Nat.lt_succ_self (N+1+i)))
        change x a d (N+1+i) ≠ x a d (N+1+i+1) at g
        rw [← Nat.add_assoc]
        omega
    specialize b (x a d (N+1)).toNat
    have := hN (N+1+(x a d (N+1)).toNat) (by omega)
    omega
  obtain ⟨n,hn,u⟩ := ex
  have h := hN n hn
  have eq : follow a d (x a d n) = x a d (n+1) := by
    unfold follow time
    rw [Function.leftInverse_invFun (x_injective a d) n]
  exact ⟨_,⟨x a d n,by omega,by omega,eq⟩,by omega⟩

lemma pairs (ha : 0 ≤ a) (b t : ℤ) (hb : 0 ≤ b) (ht : 0 < t) :
    ∃ i, b < i ∧ i < follow a d i ∧ i+t < follow a d (i+t) := by
  obtain ⟨w,hw,cw⟩ := (climbs a d ha).exists_subset_card_eq (2*b+t+2).toNat
  have ti : Set.InjOn (time a d) (Set.Ioi 0) := by
    intro i hi j hj h
    exact (at_time a d ha hi).symm.trans ((congrArg (x a d) h).trans (at_time a d ha hj))
  have fi : Set.InjOn (follow a d) (Set.Ioi 0) := by
    intro i hi j hj h
    exact ti hi hj (Nat.succ.inj (x_injective a d h))
  apply translated (follow a d) (fun i _ => x_succ_pos a d _) fi _ _ b t hb ht w
  · intro i hi
    obtain ⟨v,hv,_,rfl⟩ := hw hi
    exact x_succ_pos a d _
  · intro i hi di h
    obtain ⟨v,hv,asc,e⟩ := hw h
    have := fi hv hi e
    subst v;omega
  · omega
  · intro i hi j hj h
    change i - follow a d i = j - follow a d j at h
    have eq : y a d (time a d i+1) = y a d (time a d j+1) := by
      rw [diff_time a d ha hi,diff_time a d ha hj];omega
    exact ti hi hj (Nat.succ.inj (y_injective a d eq))
  · intro i hi h
    have := y_succ_ne a d (time a d i)
    rw [diff_time a d ha hi,h] at this
    omega
#print axioms pairs
end Signed
