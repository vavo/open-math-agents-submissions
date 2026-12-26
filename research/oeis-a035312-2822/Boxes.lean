import Cubic
import Mathlib.Data.Finset.Prod
namespace OMA.S_oeis_a035312
open Finset
variable {T : ℕ → ℕ → ℕ} {n x y k l i j : ℕ}

lemma shiftTrial (T : ℕ → ℕ → ℕ) (n x k : ℕ) :
    rowFrom T n x k = rowFrom T n 0 k + x := by
  induction k with
  | zero => simp [rowFrom]
  | succ k ih => rw [rowFrom,ih,rowFrom];omega

def Hit (T : ℕ → ℕ → ℕ) (n x : ℕ) (p : ℕ × ℕ × ℕ) :=
  p.1 ≤ n ∧ p.2.1 < n ∧ p.2.2 ≤ p.2.1 ∧ rowFrom T n x p.1 = T p.2.1 p.2.2

theorem pack (h : IsZorach T) (n : ℕ) (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (s : Finset (ℕ × ℕ × ℕ))
    (ok : ∀ x < T n 0, ∀ p, Hit T n x p → f p ∈ s)
    (unique : ∀ x < T n 0, ∀ y < T n 0, ∀ p q,
      Hit T n x p → Hit T n y q → f p = f q → x = y) :
    T n 0 ≤ s.card + 1 := by
  classical
  have existsHit : ∀ a : ℕ, ∃ p, a < T n 0 - 1 → Hit T n (a+1) p := by
    intro a
    by_cases ha : a < T n 0 - 1
    · have e := (h n).2.1 (a+1) (by omega)
      unfold Admissible at e
      simp only [show 1 ≤ a+1 by omega, true_and] at e
      push Not at e
      obtain ⟨k,b,i,c,j,d,v⟩ := e
      exact ⟨(k,i,j),fun _ => ⟨b,c,d,v⟩⟩
    · exact ⟨(0,0,0),fun a => (ha a).elim⟩
  choose g hg using existsHit
  have bound : (range (T n 0 - 1)).card ≤ s.card := by
    apply card_le_card_of_injOn (fun a => f (g a))
    · intro a ha
      have b := mem_range.mp ha
      exact ok (a+1) (by omega) _ (hg a b)
    · intro a ha b hb e
      have u := mem_range.mp ha
      have v := mem_range.mp hb
      exact Nat.succ.inj (unique (a+1) (by omega) (b+1) (by omega) _ _ (hg a u) (hg b v) e)
  rw [card_range] at bound
  omega

theorem crude (h : IsZorach T) (n : ℕ) : T n 0 ≤ (n+1)^3 + 1 := by
  let s := range (n+1)
  have a : (s ×ˢ s ×ˢ s).card = (n+1)^3 := by simp [s];ring
  rw [← a]
  apply pack h n id
  · rintro _ _ ⟨k,i,j⟩ ⟨b,c,d,_⟩
    change k ≤ n at b
    change i < n at c
    change j ≤ i at d
    simp [s];omega
  · rintro x _ y _ p q ⟨_,_,_,u⟩ ⟨_,_,_,v⟩ (e : p = q)
    subst q
    rw [shiftTrial] at u v
    omega
#print axioms crude
end OMA.S_oeis_a035312
