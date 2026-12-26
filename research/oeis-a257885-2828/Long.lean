import Window
open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1 Finset
namespace Signed
variable (a d : ℤ)
theorem longPairs (ha : 0 ≤ a) (t : ℤ) (ht : 0 < t) (ban : Finset ℤ) :
    ∃ i, 0 < i ∧ i+t ≤ 128*(4*(ban.card:ℤ)+6*t+2) ∧ i ∉ ban ∧ i+t ∉ ban ∧
    i+t < follow a d i ∧ i+t+t < follow a d (i+t) := by
  let m := (4*(ban.card:ℤ)+6*t+2).toNat
  have mm : (m:ℤ) = 4*(ban.card:ℤ)+6*t+2 := by unfold m;omega
  obtain ⟨e,he,ce⟩ := exists_subset_card_eq (manyRises a d m (by omega)).le
  let dest := fun i : ℕ => x a d (i+1+1)
  have di : Function.Injective dest := fun _ _ h => Nat.succ.inj (Nat.succ.inj (x_injective a d h))
  let w := e.image dest
  have cw : w.card = m := (card_image_of_injective e di).trans ce
  let src := fun j => x a d (Function.invFun (fun i => y a d (i+1)) j)
  let ex := ban ∪ (Icc 1 t).image src
  have size : (ex.card:ℤ) ≤ ban.card + t := by
    have := card_union_le ban ((Icc 1 t).image src)
    have sub : ((Icc 1 t).image src).card ≤ (Icc 1 t).card := card_image_le
    rw [Int.card_Icc] at sub
    unfold ex;omega
  have big {i : ℤ} (hi : 0 < i) (ni : i ∉ ex) (up : i < follow a d i) : i+t < follow a d i := by
    by_contra! h
    let k := time a d i
    have inj : Function.Injective (fun n => y a d (n+1)) :=
      fun _ _ eq => Nat.succ.inj (y_injective a d eq)
    apply ni
    apply mem_union_right
    refine mem_image.mpr ⟨y a d (k+1),?_,?_⟩
    · unfold k
      rw [mem_Icc,diff_time a d ha hi]
      omega
    · exact (congrArg (x a d) (Function.leftInverse_invFun inj k)).trans (at_time a d ha hi)
  have ti : Set.InjOn (time a d) (Set.Ioi 0) := by
    intro i hi j hj h
    exact (at_time a d ha hi).symm.trans ((congrArg (x a d) h).trans (at_time a d ha hj))
  have fi : Set.InjOn (follow a d) (Set.Ioi 0) := by
    intro i hi j hj h
    exact ti hi hj (Nat.succ.inj (x_injective a d h))
  have hit : ∃ i, 0 < i ∧ i+t ≤ 128*(w.card:ℤ) ∧ i ∉ ex ∧ i+t ∉ ex ∧
      i < follow a d i ∧ i+t < follow a d (i+t) := by
    apply window (follow a d) (fun i _ => x_succ_pos a d _) fi _ _ t ht ex w
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact x_succ_pos a d _
    · intro i hi down inw
      obtain ⟨j,hj,eq⟩ := mem_image.mp inw
      have h := (mem_filter.mp (he hj)).2
      rw [difference_eq] at h
      have k : j+1 = time a d i := Nat.succ.inj (x_injective a d eq)
      have eq' : x a d (j+1) = i := by rw [k,at_time a d ha hi]
      change x a d (j+1+1) = follow a d i at eq
      omega
    · omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have lt := mem_range.mp (mem_filter.mp (he hj)).1
      have := capVertex a d (j+1)
      unfold dest;omega
    · intro i hi j hj h
      change i - follow a d i = j - follow a d j at h
      have eq : y a d (time a d i+1) = y a d (time a d j+1) := by
        rw [diff_time a d ha hi,diff_time a d ha hj];omega
      exact ti hi hj (Nat.succ.inj (y_injective a d eq))
    · intro i hi h
      have := y_succ_ne a d (time a d i)
      rw [diff_time a d ha hi,h] at this
      omega
  obtain ⟨i,hi,sz,left,right,up,up'⟩ := hit
  exact ⟨i,hi,by omega,fun h => left (mem_union_left _ h),fun h => right (mem_union_left _ h),
    big hi left up,big (by omega) right up'⟩
#print axioms longPairs
end Signed
