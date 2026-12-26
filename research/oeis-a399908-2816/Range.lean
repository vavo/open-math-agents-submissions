import Middle
open Finset
open scoped Classical
namespace OMA.S_oeis_a399908
variable {a : ℕ → ℕ → ℕ}

lemma step_cost (g : greedy a) (r k : ℕ) :
    (slots a r (partialSum a r (k+1))).card ≤
      (slots a r (partialSum a r k)).card + (k+1) := by
  let S := partialSum a r k
  let U := (range (k+1)).image (fun j => S+a r j)
  have sub : slots a r (partialSum a r (k+1)) ⊆ slots a r S ∪ U := by
    intro z hz
    obtain ⟨q,f⟩ := mem_filter.mp hz
    obtain ⟨zp,b⟩ := mem_Icc.mp q
    rw [add] at b
    change z ≤ S+a r k at b
    rcases le_or_gt z S with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨zp,h⟩,f⟩)
    apply mem_union_right
    by_contra e
    have ok : allowed a r k (z-S) := by
      refine ⟨by omega,?_,?_⟩
      · exact fun j hj eq => e (mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩)
      · intro i hi j hj en
        apply f i hi j hj
        change S+(z-S) = _ at en
        omega
    have := (g r k).2 ok
    exact e (mem_image.mpr ⟨k,mem_range.mpr (by omega),by omega⟩)
  have l : U.card ≤ k+1 := card_image_le.trans (card_range _).le
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left l _))

lemma bracket (P : ℕ) : ∃ t, T t ≤ P ∧ P < T (t+1) := by
  induction P with
  | zero => exact ⟨0,by simp [T],by simp [T]⟩
  | succ P ih =>
    obtain ⟨t,h,u⟩ := ih
    by_cases w : P+1 < T (t+1)
    · exact ⟨t,by omega,w⟩
    · exact ⟨t+1,by omega,by rw [Tstep (t+1)];omega⟩

theorem middle (g : greedy a) {r k b : ℕ} (rk : r ≤ k) (m : a r k ≤ k*b) :
    a r k ≤ k+1+T r+r*b := by
  let P := partialSum a r k
  obtain ⟨t,lo,hi⟩ := bracket P
  have kt : k ≤ t := Nat.le_of_lt_succ (Tmono.lt_iff_lt.mp ((floor_tri g r k).trans_lt hi))
  have hi2 : partialSum a r (k+1) < T (t+1+b+1) := by
    rw [add]
    change P + _ < _
    nlinarith [twice (t+1),twice (t+1+b+1),Nat.mul_le_mul_right b kt]
  have rt := rk.trans kt
  have pack := packed g r t rt
  have lft := left_over g r _ _ hi2
  rw [add,Nat.mul_add r (t+1) b] at lft
  have bound := step_cost g r k
  rw [add] at bound
  have sub : slots a r P ⊆ slots a r (T t) ∪ Ioc (T t) P := by
    intro x hx
    obtain ⟨q,hf⟩ := mem_filter.mp hx
    obtain ⟨pos,le⟩ := mem_Icc.mp q
    rcases le_or_gt x (T t) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,h⟩,hf⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨h,le⟩)
  have up := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Ioc] at up
  have key (c s : ℕ) : T (c+s)+T s=T c+s*(c+s+1) := by
    nlinarith [twice (c+s),twice s,twice c]
  have eq := key (t-r) r
  rw [Nat.sub_add_cancel rt] at eq
  unfold P at *
  omega

#print axioms middle
end OMA.S_oeis_a399908
