import Mixed
open OMA.S_oeis_a352920 Finset
namespace Walk

noncomputable section
def large (N i q : ℕ) := (range (N+1)).filter fun j => q < b (j+2) / 2^i
def block (N i q : ℕ) := (seen N).filter fun x => x / 2^i = q
end

theorem nesting {j i h : ℕ} (low : b (j+1) < 2^i)
    (lt : h < b (j+2) / 2^i) :
    b (j+2) % 2^i + 2^i*h ∈ seen j := by
  let x := b (j+2) % 2^i + 2^i*h
  have modx : x % 2^i = b (j+2) % 2^i := by
    unfold x;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have rank : x / 2^i = h := by
    unfold x
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos i)),Nat.zero_add]
  have clear : x &&& b (j+1) = 0 := by
    have l := Nat.mod_add_div (x &&& b (j+1)) (2^i)
    rw [Nat.and_mod_two_pow,modx,←Nat.and_mod_two_pow,(valid j).2.2,
      Nat.and_div_two_pow,Nat.div_eq_of_lt low,Nat.and_zero,Nat.mul_zero,
      Nat.zero_mod,Nat.zero_add] at l
    exact l.symm
  change x ∈ seen j
  rw [seen,mem_insert,List.mem_toFinset]
  by_contra! no
  have le : b (j+2) / 2^i ≤ x / 2^i := Nat.div_le_div_right (least (Nat.pos_of_ne_zero no.1) no.2 clear)
  rw [rank] at le
  omega

theorem bandUpper (N i q : ℕ) :
    (large N i q).card ≤ (block N i q).card + (returns N i).card := by
  let L := (large N i q) \ (returns N i)
  have detail : ∀ j ∈ L, b (j+1) < 2^i ∧ cap i (b (j+1)) q ∈ block N i q := by
    intro j hj
    obtain ⟨mem,nr⟩ := mem_sdiff.mp hj
    obtain ⟨idx,hi⟩ := mem_filter.mp mem
    have e := flow.mp (le_refl (b (j+2)/2^i))
    have low : b (j+1) < 2^i := by
      by_contra! h
      exact nr (mem_filter.mpr ⟨idx,h,e 0 (by omega) (Nat.zero_and _)⟩)
    have eq := e q hi (by rw [Nat.div_eq_of_lt low,Nat.and_zero])
    refine ⟨low,mem_filter.mpr ⟨?_,cap_high ..⟩⟩
    rw [seen,mem_insert,List.mem_toFinset] at eq ⊢
    exact eq.imp_right (mono (Nat.le_of_lt_succ (mem_range.mp idx)) _)
  have count : L.card ≤ (block N i q).card := by
    refine card_le_card_of_injOn (fun j => cap i (b (j+1)) q)
      (fun j hj => (detail j hj).2) ?_
    intro j hj k hk eq
    have h := congrArg (fun x => cap i x 0) eq
    dsimp only at h
    rw [cap_flip (detail j hj).1, cap_flip (detail k hk).1] at h
    exact Nat.succ.inj (unique h)
  have sub : large N i q ⊆ L ∪ returns N i := by
    intro j hj
    by_cases h : j ∈ returns N i
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add count (le_refl _)))
end Walk
#print axioms Walk.nesting
#print axioms Walk.bandUpper

namespace Walk
theorem bandLower {N i q : ℕ} (hi : 1 < 2^i) (hq : 0 < q)
    (full : ∀ x ∈ block N i q, cap i x 0 ∈ seen N) :
    (block N i q).card ≤ (large N i q).card + 2*(returns N i).card := by
  let R := returns N i
  let bad := R.image (fun k => b (k+1)) ∪ R.image (fun k => b (k+2))
  let clean := block N i q \ bad
  have put : ∀ x ∈ clean, ∃ t ∈ large N i q, b (t+1) = cap i x 0 := by
    intro x hx
    obtain ⟨mem,good⟩ := mem_sdiff.mp hx
    have h := full x mem
    obtain ⟨pre,eq⟩ := mem_filter.mp mem
    have ge : 2^i ≤ x := by
      by_contra! small
      rw [Nat.div_eq_of_lt small] at eq
      omega
    rw [seen,mem_insert,List.mem_toFinset] at pre h
    obtain ⟨k,hk,ek⟩ := occurred (pre.resolve_left (by omega))
    cases k with
    | zero => rw [one] at ek;omega
    | succ k =>
      have fresh : cap i x 0 ∉ seen (k+1) := by
        intro u
        have ret : k+1 ∈ R := mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [ek];exact ⟨ge,u⟩⟩
        exact good (mem_union_left _ (mem_image.mpr ⟨k+1,ret,ek⟩))
      have low : b (k+1) < 2^i := by
        by_contra! e
        have d := flow.mp (show q ≤ b (k+2) / 2^i by rw [ek,eq])
        have ret : k ∈ R := mem_filter.mpr ⟨mem_range.mpr (by omega),e,d 0 hq (Nat.zero_and _)⟩
        exact good (mem_union_right _ (mem_image.mpr ⟨k,ret,ek⟩))
      rw [seen,mem_insert,List.mem_toFinset,not_or] at fresh
      obtain ⟨t,ht,et⟩ := occurred (h.resolve_left fresh.1)
      have later : k+1 < t := by
        by_contra! rev
        exact fresh.2 (mono rev _ (et ▸ here t))
      refine ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,et⟩
      apply flow.mpr
      intro r hr _
      rw [et]
      change inv i (cap i x 0 % 2^i) + 2^i*r ∈ seen t
      rw [cap_low,inv_inv]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with e|e
      · rw [e,←eq,Nat.mod_add_div,seen]
        exact mem_insert_of_mem (List.mem_toFinset.mpr (mono later.le _ (ek ▸ here (k+1))))
      have u := nesting (h:=r) low (by rw [ek,eq];exact e)
      rw [ek,seen,mem_insert,List.mem_toFinset] at u
      rw [seen,mem_insert,List.mem_toFinset]
      exact u.imp_right (mono (by omega : k ≤ t) _)
  choose! dest hd he using put
  have bound : clean.card ≤ (large N i q).card := by
    refine card_le_card_of_injOn dest hd ?_
    intro x hx y hy same
    have rank : x / 2^i = y / 2^i :=
      (mem_filter.mp (mem_sdiff.mp hx).1).2.trans (mem_filter.mp (mem_sdiff.mp hy).1).2.symm
    have e := he x hx
    rw [same,he y hy] at e
    have z := congrArg (fun w => inv i (w % 2^i)) e
    rw [cap_low,cap_low,inv_inv,inv_inv] at z
    exact (Nat.mod_add_div x (2^i)).symm.trans (by rw [rank,←z,Nat.mod_add_div])
  have sub : block N i q ⊆ clean ∪ bad := by
    intro x hx
    by_cases e : x ∈ bad
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  rw [Nat.two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add bound ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))))
end Walk
#print axioms Walk.bandLower
