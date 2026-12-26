import Ledger
namespace Ledger
open OMA.S_oeis_a369825 OMA.PrimeEntrance UniqueFactorizationMonoid

/-- The same lag value cannot be charged in two different stages. -/
theorem count (I : Finset ℕ) (D q : ℕ) (hq : 2 ≤ q)
    (h : ∀ i ∈ I, 3 ≤ i ∧ ¬ q ∣ (history (i-2)).prod ∧
      radical (history (i-1)).prod ≤ a i ∧
      radical (a (i-2)) ≤ D) :
    I.card ≤ ((Finset.range (D*q+1)).filter (fun x => radical x ≤ D)).card := by
  refine Finset.card_le_card_of_injOn (fun i => a (i-2)) ?_ ?_
  · intro i hi
    obtain ⟨hi',hf,_,hd⟩ := h i hi
    have hl := (small (i-2) q (by omega) hq hf).trans (Nat.mul_le_mul_right q hd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),hd⟩
  · intro i hi j hj he
    have hi' := (h i hi).1
    have hj' := (h j hj).1
    have : i-2=j-2 := injective (by omega) (by omega) he
    omega

theorem exceed (i : ℕ) (hi : 3 ≤ i) :
    ∃ w m : ℕ, 0 < w ∧ a i = w*m ∧
    (radical (history (i-1)).prod ≤ a i ↔ radical (a (i-2)) ≤ m) ∧
    ∀ j, 0 < j → j < m → w*j ∈ history (i-1) := by
  obtain ⟨w,m,hw,_,he,hr,hb⟩ := step i hi
  exact ⟨w,m,hw,he,by rw [he,hr,Nat.mul_le_mul_left_iff hw],hb⟩

#print axioms count
#print axioms exceed
end Ledger
