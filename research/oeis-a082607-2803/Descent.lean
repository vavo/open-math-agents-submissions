import Ray
import Split

namespace Ray

theorem run {a : ℕ → ℕ} (ha : Walk a) {i c r : ℕ}
    (recAt : ∀ n, i ≤ n → ∀ j ≤ n, a j ≤ a n)
    (up : ∀ n, i ≤ n → a n < a (n+1))
    (hc : c*a i = r^2 + 1)
    (least : ∀ n, i ≤ n → ∀ d t : ℕ, d*a n = t^2+1 → c ≤ d) (j : ℕ) :
    a (i+j) = a i + 2*r*j + c*j^2 ∧ c*a (i+j) = (r+c*j)^2+1 := by
  induction j with
  | zero => simp [hc]
  | succ j ih =>
    have h := step ha (recAt (i+j) (by omega)) (up (i+j) (by omega)) ih.2
      (least (i+j) (by omega))
    rw [← Nat.add_assoc]
    constructor
    · rw [h.1,ih.1];ring
    · rw [h.2];ring

theorem descents {a : ℕ → ℕ} (ha : Walk a) (N : ℕ) :
    ∃ i ≥ N, a (i+1) < a i := by
  classical
  by_contra H
  have up : ∀ i, N ≤ i → a i < a (i+1) := by
    intro i hi
    have h := (ha.2 i).1.1 i le_rfl
    exact lt_of_not_ge (fun h' => H ⟨i,hi,lt_of_le_of_ne h' (Ne.symm h)⟩)
  have bound : ∀ m, ∃ B, ∀ j ≤ m, a j ≤ B := by
    intro m
    induction m with
    | zero => exact ⟨a 0, by intro j hj; rw [show j = 0 by omega]⟩
    | succ m ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨B+a (m+1),fun j hj => ?_⟩
      by_cases h : j ≤ m
      · have := hB j h
        omega
      · rw [show j=m+1 by omega];omega
  obtain ⟨B,hB⟩ := bound N
  have growth : ∀ n, N ≤ n → ∀ j, N ≤ j → j ≤ n → a j + (n-j) ≤ a n := by
    intro n hn j hj hjn
    induction n, hjn using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have := up n (by omega)
      have := ih (by omega)
      omega
  have record : ∀ n, N+B ≤ n → ∀ j ≤ n, a j ≤ a n := by
    intro n hn j hj
    by_cases h : N ≤ j
    · have := growth n (by omega) j h hj
      omega
    · have := growth n (by omega) N le_rfl (by omega)
      have := hB j (by omega)
      omega
  let P := fun c => ∃ i ≥ N+B, ∃ r : ℕ, c*a i=r^2+1
  obtain ⟨s,hs⟩ := (ha.2 (N+B)).1.2
  have hp : ∃ c, P c := ⟨_,_,le_rfl,s,hs⟩
  let c := Nat.find hp
  obtain ⟨i,hi,r,hr⟩ := Nat.find_spec hp
  have hc : 0 < c := Nat.pos_of_ne_zero (by
    change c*a i = r^2+1 at hr
    intro h; rw [h,zero_mul] at hr;omega)
  have least : ∀ n, N+B ≤ n → ∀ d t : ℕ, d*a n = t^2+1 → c ≤ d :=
    fun n hn d t h => Nat.find_min' hp ⟨n, hn, t, h⟩
  have h3 := run ha (i:=i) (fun n hn => record n (by omega))
    (fun n hn => up n (by omega)) hr (fun n hn => least n (by omega)) 3
  let j := i+3
  let q := a j
  let r₀ := r+c*3
  have hq : 2*r₀ < q := by
    have hv : q = a i + 2*r*3+c*3^2 := h3.1
    unfold r₀
    omega
  have hcr : c*q=r₀^2+1 := h3.2
  obtain ⟨t,hqt,htx,ht,hz⟩ := split hcr (by unfold r₀;omega) hq
  have ray := run ha (i:=j) (fun n hn => record n (by omega))
    (fun n hn => up n (by omega)) hcr (fun n hn => least n (by omega))
  have hx := (ray (q^2)).1
  change a (j+q^2) = q + 2*r₀*q^2 + c*(q^2)^2 at hx
  rw [← hx] at htx ht
  have small : a (j+q^2+1) ≤ t := by
    apply (ha.2 (j+q^2)).2
    refine ⟨fun l hl he => ?_, ht⟩
    by_cases hj : l ≤ j
    · have : a l ≤ q := record j (by omega) l hj
      omega
    · apply hz
      refine ⟨r₀+c*(l-j), ?_⟩
      rw [← he]
      have h := (ray (l-j)).2
      rwa [show j+(l-j)=l by omega] at h
  have := up (j+q^2) (by omega)
  omega
end Ray
