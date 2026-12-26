import Visit
open Finset
namespace Signed

lemma mass (a d b m n t s : ℤ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (count : a + d = n - b) (total : 2*a^2-t*a+2*d^2+2*m*d-2*s ≤ n*(n+1))
    (large : 4*b+2*t+2 ≤ m) (size : n = 128*m) (small : s ≤ m*(16*m+3)) : False := by
  have g := mul_le_mul_of_nonneg_right large (show 0 ≤ n by omega)
  have h : t*a ≤ t*n := mul_le_mul_of_nonneg_left (by omega) ht
  have e : 2*a^2+2*d^2 = (n-b)^2+(a-d)^2 := by rw [← count];linarith
  have l : 2*m*d = m*(n-b) - m*(a-d) := by rw [← count];linarith
  have r : m*b ≤ m^2 := by nlinarith [mul_le_mul_of_nonneg_left (show b ≤ m by omega) (show 0 ≤ m by omega)]
  have q : m*n = 128*m^2 := by rw [size];linarith
  nlinarith [sq_nonneg (2*(a-d)-m),sq_nonneg b,show 2 ≤ m by omega]

theorem window (f : ℤ → ℤ) (hf : ∀ i, 0 < i → 0 < f i)
    (inj : Set.InjOn f (Set.Ioi 0)) (diff : Set.InjOn (fun i => i-f i) (Set.Ioi 0))
    (ne : ∀ i, 0 < i → f i ≠ i)
    (t : ℤ) (ht : 0 < t) (ex w : Finset ℤ) (wp : ∀ i ∈ w, 0 < i)
    (avoid : ∀ i, 0 < i → f i < i → f i ∉ w)
    (many : 4*(ex.card:ℤ)+2*t+2 ≤ w.card)
    (limit : ∀ i ∈ w, i ≤ 16*(w.card:ℤ)+3) :
    ∃ i, 0 < i ∧ i+t ≤ 128*(w.card:ℤ) ∧ i ∉ ex ∧ i+t ∉ ex ∧ i < f i ∧ i+t < f (i+t) := by
  let n := 128*w.card
  let base := Icc (1:ℤ) n
  let r := base \ ex
  let a := r.filter fun i => i < f i
  let d := r.filter fun i => ¬ i < f i
  have pos {i} (hi : i ∈ r) : 0 < i := (mem_Icc.mp (mem_sdiff.mp hi).1).1
  have up {i} (hi : i ∈ a) : i ∈ r := (mem_filter.mp hi).1
  have dn {i} (hi : i ∈ d) : 0 < i := pos (mem_filter.mp hi).1
  have dec {i} (hi : i ∈ d) : f i < i :=
    lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hi).2) (ne i (dn hi))
  by_contra! bad
  have high := rise_bound a t ht (fun _ hi => pos (up hi)) (by
    intro i hi hi'
    have lim := (mem_Icc.mp (mem_sdiff.mp (up hi')).1).2
    apply (bad i (pos (up hi)) (by unfold n at lim;omega) (mem_sdiff.mp (up hi)).2
      (mem_sdiff.mp (up hi')).2 (mem_filter.mp hi).2).not_gt
    exact (mem_filter.mp hi').2)
  have low := fall_bound d w f (fun i hi => hf i (dn hi)) (fun _ => dec)
    (inj.mono fun _ hi => dn hi) (diff.mono fun _ hi => dn hi) wp (by
      apply disjoint_left.mpr
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact avoid j (dn hj) (dec hj))
  have cards : a.card+d.card = r.card := by
    unfold a d
    rw [card_filter_add_card_filter_not]
  have ss : (∑ i ∈ a, i) + (∑ i ∈ d, i) = ∑ i ∈ r, i :=
    sum_filter_add_sum_filter_not r (fun i => i < f i) id
  have c := cap n
  have sub : r ⊆ base := sdiff_subset
  have bound := sum_le_sum_of_subset_of_nonneg sub
    (f := id) (fun i hi _ => (show (0:ℤ) < i from (mem_Icc.mp hi).1).le)
  simp only [id,base] at bound
  have size : base.card = n := by unfold base; rw [Int.card_Icc];omega
  have upper := card_le_card sub
  have lower : base.card - ex.card ≤ r.card := le_card_sdiff _ _
  have sumW := sum_le_sum limit
  rw [sum_const,nsmul_eq_mul] at sumW
  apply mass (a.card:ℤ) d.card ((n:ℤ)-r.card) w.card n t (∑ i ∈ w, i)
    (by omega) (by omega) (by omega) ht.le (by omega) _ (by omega) (by unfold n;omega) sumW
  linarith only [high,low,ss,bound,c]
#print axioms window
end Signed
