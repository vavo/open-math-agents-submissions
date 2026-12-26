import Pair
open Finset
namespace Signed
lemma combine (a d b m n t s : ℤ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (count : a + d = n - b) (mass : 2*a^2-t*a+2*d^2+2*m*d-2*s ≤ n*(n+1))
    (large : 2*b+t+2 ≤ m) (size : 2*m^2+2*s < n) : False := by
  have g : (2*b+t+2)*(n-b) ≤ m*(n-b) := by
    apply mul_le_mul_of_nonneg_right large
    omega
  have h : t*a ≤ t*n := mul_le_mul_of_nonneg_left (by omega) ht
  have y : m*b ≤ m^2 := by nlinarith
  have x : m*(a-d) ≤ (a-d)^2+m^2 := by nlinarith [sq_nonneg (a-d-m)]
  have e : 2*a^2+2*d^2 = (n-b)^2+(a-d)^2 := by rw [← count];linarith
  have l : 2*m*d = m*(n-b) - m*(a-d) := by rw [← count];linarith
  nlinarith

theorem translated (f : ℤ → ℤ) (hf : ∀ i, 0 < i → 0 < f i)
    (inj : Set.InjOn f (Set.Ioi 0)) (diff : Set.InjOn (fun i => i-f i) (Set.Ioi 0))
    (ne : ∀ i, 0 < i → f i ≠ i)
    (b t : ℤ) (hb : 0 ≤ b) (ht : 0 < t)
    (w : Finset ℤ) (wp : ∀ i ∈ w, 0 < i)
    (avoid : ∀ i, 0 < i → f i < i → f i ∉ w)
    (many : 2*b+t+2 ≤ w.card) :
    ∃ i, b < i ∧ i < f i ∧ i+t < f (i+t) := by
  let n := (2*(w.card:ℤ)^2+2*(∑ i ∈ w, i)+b+1).toNat
  have nz : 2*(w.card:ℤ)^2+2*(∑ i ∈ w, i) < n := by unfold n; omega
  have bn : b ≤ n := by
    have : 0 ≤ ∑ i ∈ w, i := sum_nonneg fun i hi => (wp i hi).le
    unfold n
    have := sq_nonneg (w.card:ℤ)
    omega
  let r := Icc (b+1) (n:ℤ)
  let a := r.filter fun i => i < f i
  let d := r.filter fun i => ¬ i < f i
  have bp {i} (hi : i ∈ r) : b < i := (mem_Icc.mp hi).1
  have up {i} (hi : i ∈ a) : b < i := bp (mem_filter.mp hi).1
  have dn {i} (hi : i ∈ d) : 0 < i := lt_of_le_of_lt hb (bp (mem_filter.mp hi).1)
  have dec {i} (hi : i ∈ d) : f i < i :=
    lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hi).2) (ne i (dn hi))
  by_contra! bad
  have high := rise_bound a t ht (fun _ hi => lt_of_le_of_lt hb (up hi)) (by
    intro i hi hi'
    exact (bad i (up hi) (mem_filter.mp hi).2).not_gt (mem_filter.mp hi').2)
  have low := fall_bound d w f (fun i hi => hf i (dn hi)) (fun _ => dec)
    (inj.mono fun _ hi => dn hi) (diff.mono fun _ hi => dn hi) wp (by
      apply disjoint_left.mpr
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact avoid j (dn hj) (dec hj))
  have cards : (a.card:ℤ)+d.card = n-b := by
    unfold a d
    rw [← Nat.cast_add,card_filter_add_card_filter_not]
    unfold r
    rw [Int.card_Icc];omega
  have ss : (∑ i ∈ a, i) + (∑ i ∈ d, i) = ∑ i ∈ r, i :=
    sum_filter_add_sum_filter_not r (fun i => i < f i) id
  have c := cap n
  have sub : r ⊆ Icc (1:ℤ) n := fun i hi =>
    mem_Icc.mpr ⟨lt_of_le_of_lt hb (bp hi),(mem_Icc.mp hi).2⟩
  have bound := sum_le_sum_of_subset_of_nonneg sub
    (f := id) (fun i hi _ => (show (0:ℤ) < i from (mem_Icc.mp hi).1).le)
  simp only [id] at bound
  exact combine _ _ _ _ _ _ _ (Int.natCast_nonneg a.card) (Int.natCast_nonneg d.card) hb ht.le cards
    (by linarith only [high,low,ss,c,bound]) many nz
#print axioms translated
end Signed
