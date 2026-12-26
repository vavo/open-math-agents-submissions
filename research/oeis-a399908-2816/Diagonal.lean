import Rank
open Finset
open scoped Classical
namespace OMA.S_oeis_a399908
variable {a : ℕ → ℕ → ℕ}

lemma sweep (g : greedy a) (k r X : ℕ) (h : (slots a r X).card ≤ T k) :
    X < a (r+k) 0 := by
  induction k generalizing r with
  | zero =>
    rw [Nat.add_zero]
    by_contra! le
    have pos := (g r 0).1.1
    have hm : a r 0 ∈ slots a r X := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,le⟩,?_⟩
      intro i hi j hj e
      apply (g r 0).1.2.2 i hi j hj
      simp [partialSum] at e ⊢
      exact e.symm
    have := card_pos.mpr ⟨_,hm⟩
    rw [show T 0 = 0 by simp [T]] at h
    omega
  | succ k ih =>
    rw [show r+(k+1) = r+1+k by omega]
    exact ih (r+1) (gap g h)

theorem diagonal (g : greedy a) (r k : ℕ) :
    partialSum a r k < a (r+k) 0 :=
  sweep g k r _ (cost g r k)

theorem double (g : greedy a) {r k : ℕ} (hk : 0 < k) (big : a r 0 ≤ a r k+1) :
    2 * a r 0 ≤ a (r+(k+1)) 0 := by
  have w := (inc g r).monotone (show 1 ≤ k from hk)
  have u : partialSum a r 1 = a r 0 := by simp [partialSum]
  have v := diagonal g r (k+1)
  rw [add] at v
  omega

#print axioms diagonal
#print axioms double
end OMA.S_oeis_a399908
