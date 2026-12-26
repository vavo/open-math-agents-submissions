import Charges
open Finset
namespace OMA.S_oeis_a399903
open scoped Classical
noncomputable def occupied (a : ℕ → ℕ → ℕ) (r y : ℕ) :=
  (Icc 1 y).filter fun x => ¬ Available a r x

theorem cut_charge {a c : ℕ → ℕ → ℕ} (h : IsConstruction a c) (r b : ℕ) :
    let u := c r b
    let s := sumPrefix a r u
    s ≤ (∑ z ∈ range u, (z+1)) + 2 * (occupied a r s).card := by
  induction b with
  | zero => simp [h.1,sumPrefix]
  | succ b ih =>
    let u := c r b
    let s := sumPrefix a r u
    let v := c r (b+1)
    let t := sumPrefix a r v
    let Q := occupied a r s
    let R := occupied a r t
    change s ≤ (∑ z ∈ range u, (z+1)) + 2 * Q.card at ih
    change t ≤ (∑ z ∈ range v, (z+1)) + 2 * R.card
    have up : s ≤ t := by
      apply (increasing h r).monotone
      obtain ⟨_,_,⟨_,hv,_⟩|⟨_,_,hv⟩⟩ := step h r b <;> unfold u v <;> omega
    have sub : Q ⊆ R := by
      intro y hy
      obtain ⟨m,n⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨Icc_subset_Icc_right up m,n⟩
    have cards := card_sdiff_add_card_eq_card sub
    obtain ⟨k,hk,d,e⟩ := h.2 r b
    have kbound : k ≤ u+1 := least_le hk
    by_cases ok : Available a r (s+k)
    · have hv : v = u+1 := (d ok).2
      have ts : t = s+k := by rw [show t = sumPrefix a r v from rfl,hv,add,(d ok).1]
      rw [hv,sum_range_succ]
      omega
    · have hv : v = u+2 := (e ok).2.2
      have ts : t = s+a r u+k := by
        change sumPrefix a r v = _
        rw [hv,add,add,(e ok).2.1]
      have ub := charge (e ok).1 (R \ Q) (by
        intro y hy yl bad
        change s < y at hy
        change y ≤ s+a r u+k at yl
        rw [← ts] at yl
        apply mem_sdiff.mpr
        refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,yl⟩,bad⟩,?_⟩
        exact fun hq => hy.not_ge (mem_Icc.mp (mem_filter.mp hq).1).2)
      change a r u ≤ u+2+2*(R \ Q).card at ub
      rw [hv,sum_range_succ,sum_range_succ]
      omega

#print axioms cut_charge
end OMA.S_oeis_a399903
