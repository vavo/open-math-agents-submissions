import Pulse
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
open Finset
namespace OMA.S_mse_1022617
open scoped Classical
variable {a : ℕ → Option ℕ} {i T U N : ℕ}

def val (a : ℕ → Option ℕ) (i : ℕ) := (a i).getD 0
def high (a : ℕ → Option ℕ) (N T : ℕ) := (range N).filter (fun i => T < val a i)

lemma witness (h : T < val (nextRow a) i) :
    ∃ j, i < j ∧ T < val a j ∧ ∀ k, i < k → k < j →
      a k ≠ none → val a k < val a i := by
  unfold val nextRow at h
  cases e : a i with
  | none => simp [e] at h
  | some v =>
    rw [e] at h
    dsimp only at h
    split at h
    next q =>
      obtain ⟨l,w,b,u⟩ := Nat.find_spec q
      refine ⟨Nat.find q,l,?_,?_⟩
      · simp [val,b] at h ⊢
        omega
      · intro k lk uk nk
        cases f : a k with
        | none => contradiction
        | some x =>
          have n := Nat.find_min q uk
          have : x < v := by
            by_contra! ge
            exact n ⟨lk,x,f,ge⟩
          simpa [val,f,e]
    next => simp at h

lemma present (h : T < val (nextRow a) i) : a i ≠ none := by
  intro e
  simp [val,nextRow,e] at h

theorem budget (a : ℕ → Option ℕ) (N U T : ℕ) :
    (high (nextRow a) N T).card ≤
      (high a N U).card + ((high a N T).card+1)*(U+1) := by
  let D := (high (nextRow a) N T) \ high a N U
  let S := insert N (high a N T)
  let f (i : ℕ) := (sInf {j | i < j ∧ j ∈ S}, val a i)
  have prop (i) (hi : i ∈ D) : i < N ∧ T < val (nextRow a) i ∧ val a i ≤ U ∧
      i < (f i).1 ∧ (f i).1 ∈ S := by
    obtain ⟨v,u⟩ := mem_sdiff.mp hi
    obtain ⟨q,h⟩ := mem_filter.mp v
    have ni := mem_range.mp q
    have ex : {j | i < j ∧ j ∈ S}.Nonempty := ⟨N,ni,mem_insert_self ..⟩
    exact ⟨ni,h,le_of_not_gt (fun gt => u (mem_filter.mpr ⟨q,gt⟩)),Nat.sInf_mem ex⟩
  have sub : D.image f ⊆ S ×ˢ range (U+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,b,_,u⟩ := prop i hi
    exact mem_product.mpr ⟨u,mem_range.mpr (Nat.lt_succ_of_le b)⟩
  have clash (i k) (hi : i ∈ D) (hk : k ∈ D) (lt : i<k) (eq : f i=f k) : False := by
    obtain ⟨_,h,_,_,_⟩ := prop i hi
    obtain ⟨kn,hk',_,kl,_⟩ := prop k hk
    obtain ⟨j,l,g,u⟩ := witness h
    have upper : k < j := by
      by_cases b : j<N
      · have mem : j ∈ {z | i<z ∧ z∈S} :=
          ⟨l,mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr b,g⟩)⟩
        rw [← eq] at kl
        exact kl.trans_le (Nat.sInf_le mem)
      · omega
    exact (u k lt upper (present hk')).ne (congrArg Prod.snd eq.symm)
  have inj : Set.InjOn f D := by
    intro i hi k hk eq
    rcases lt_trichotomy i k with h|h|h
    · exact (clash i k hi hk h eq).elim
    · exact h
    · exact (clash k i hk hi h eq.symm).elim
  have c := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range] at c
  have u : S.card ≤ (high a N T).card+1 := card_insert_le ..
  have w := c.trans (Nat.mul_le_mul_right _ u)
  have b := card_le_card (show high (nextRow a) N T ⊆ D ∪ high a N U from by
    intro i hi
    by_cases h : i ∈ high a N U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact b.trans ((card_union_le ..).trans ((Nat.add_le_add_right w _).trans (Nat.add_comm ..).le))
#print axioms budget
end OMA.S_mse_1022617
