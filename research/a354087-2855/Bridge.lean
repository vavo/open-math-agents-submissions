import Base
import Boundary

-- Uses the original sequence, and the R2 lemmas of Cameron-Lyons
-- with the R1 contributions acknowledged in that reduction.
open Finset OMA.S_oeis_a354087 OMA.R_oeis_a354087_R2

namespace Rise
noncomputable abbrev val (j : ℕ) := (terms j).headD 0

theorem lost {B : ℕ} (tail : ∀ j ≥ B, Odd (val j)) (p : ℕ) :
    ∃ K, ∀ j ≥ K, 1 < p → p ∣ val j → ¬ p ∣ val (j+1) := by
  by_cases ok : 1 < p ∧ Odd p
  · obtain ⟨M,m1,bd⟩ := missing_even tail
    obtain ⟨H,hH⟩ := fixed_window m1 bd ok.1 ok.2
    let L := H + 2*(p*p) + 2
    obtain ⟨K,large⟩ := escapes (2^L)
    let I := Ico 1 L
    let gaps := fun j => I.filter (fun i => (val j).testBit i = false)
    have few (j : ℕ) (hj : B+K ≤ j) (dv : p ∣ val j) :
        (gaps j).card ≤ p*p := by
      have high := large (j+1) (by omega)
      obtain ⟨a,ha,al,am,on⟩ := hH j (tail _ (by omega)) dv
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (show H ≤ L by unfold L; omega)).trans high)
      apply sparse_at_rise ok.1 ok.2 dv bd high a ha (by unfold L; omega) am on
      intro i hi
      obtain ⟨b,c⟩ := mem_filter.mp hi
      exact ⟨(mem_Ico.mp b).1,(mem_Ico.mp b).2,c⟩
    refine ⟨B+K,fun j hj _ d f => ?_⟩
    have sub : I ⊆ gaps j ∪ gaps (j+1) := by
      intro i hi
      have ne := no_shared_high (tail j (by omega)) (tail (j+1) (by omega))
        (show 0 < i from (mem_Ico.mp hi).1)
      by_cases h : (val j).testBit i = true
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,Bool.eq_false_iff.mpr (fun s => ne ⟨h,s⟩)⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,Bool.eq_false_iff.mpr h⟩)
    have sz := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (few j hj d) (few (j+1) (by omega) f)))
    simp only [I,L,Nat.card_Ico] at sz
    omega
  · exact ⟨B,fun j hj gt d => (ok ⟨gt,odd_divisor (tail j hj) d⟩).elim⟩

theorem grows {B : ℕ} (tail : ∀ j ≥ B, Odd (val j)) (b : ℕ) :
    ∃ K, ∀ j ≥ K, Rougher b (val j) := by
  obtain ⟨K,limit⟩ := uniform_limit (n:=b)
    (fun p j => 1 < p → p ∣ val j → ¬ p ∣ val (j+1)) (fun p _ => lost tail p)
  refine ⟨K,fun j hj => ?_⟩
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (common_large j).ne'
  have one := d.trans (Nat.gcd_dvd_left ..)
  exact ⟨p,pr,one,lt_of_not_ge fun small =>
    limit j hj p small pr.one_lt one (d.trans (Nat.gcd_dvd_right ..))⟩

#print axioms grows
end Rise
