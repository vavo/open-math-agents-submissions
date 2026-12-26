import Base
namespace OMA.S_oeis_a004000

private theorem ten : 1 < (10:ℕ) := by decide

private theorem cap {l : List ℕ} {y k : ℕ} (p : l.Perm (Nat.digits 10 y))
    (len : l.length ≤ k) : Nat.ofDigits 10 l < 10^k := by
  exact lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length ten (fun _ hx =>
    Nat.digits_lt_base ten (p.mem_iff.mp hx))) (Nat.pow_le_pow_right (by decide) len)

private theorem masks {y k : ℕ} (hy : y < 10^k) :
    rev y < 10^k ∧ sortDigits y < 10^k := by
  have h := (Nat.digits_length_le_iff ten y).mpr hy
  have a := List.mergeSort_perm (Nat.digits 10 y) (fun x y => decide (x ≤ y))
  exact ⟨cap (List.reverse_perm _) (by simpa),cap ((List.reverse_perm _).trans a)
    (by rw [List.length_reverse,a.length_eq];exact h)⟩

private theorem digit {n k : ℕ} (h : 10^k ≤ n) :
    (n / 10^k) % 10 ∈ Nat.digits 10 n := by
  have p : 0 < 10^k := Nat.pow_pos (by decide)
  have hd := (Nat.one_le_div_iff p).mpr h
  rw [Nat.self_div_pow_eq_ofDigits_drop k n ten] at hd ⊢
  generalize hr : (Nat.digits 10 n).drop k = l at hd ⊢
  apply List.mem_of_mem_drop (i:=k)
  rw [hr]
  cases l with
  | nil => simp at hd
  | cons x xs =>
    have e : x ∈ Nat.digits 10 n := List.mem_of_mem_drop (i:=k) (by rw [hr]; simp)
    have xt := Nat.digits_lt_base ten e
    rw [Nat.ofDigits_cons]
    simp [Nat.mod_eq_of_lt xt]

private theorem small {y k a : ℕ} (hy : y < 10^(k+1)) (ha : a ∈ Nat.digits 10 y)
    : sortDigits y < 10^k * (a+1) := by
  have p := List.mergeSort_perm (Nat.digits 10 y) (fun x y => decide (x ≤ y))
  have s := List.pairwise_mergeSort' (r:=(· ≤ ·)) (Nat.digits 10 y)
  change List.Pairwise (· ≤ ·) ((Nat.digits 10 y).mergeSort (fun x y => decide (x ≤ y))) at s
  unfold sortDigits
  generalize hs : (Nat.digits 10 y).mergeSort (fun x y => decide (x ≤ y)) = l at p s ⊢
  have mem := p.mem_iff.mpr ha
  have len := p.length_eq.trans_le ((Nat.digits_length_le_iff ten y).mpr hy)
  cases l with
  | nil => simp at mem
  | cons x xs =>
    have xu : x ≤ a := by
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact (List.pairwise_cons.mp s).1 _ h
    have xt : xs.length ≤ k := by simpa using len
    have bound : Nat.ofDigits 10 xs.reverse < 10^k := by
      have h := Nat.ofDigits_lt_base_pow_length (l:=xs.reverse) ten (fun i hi =>
        Nat.digits_lt_base ten (p.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_reverse.mp hi))))
      rw [List.length_reverse] at h
      exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) xt)
    rw [Nat.ofDigits_reverse_cons,Nat.mul_add,Nat.mul_one]
    have lm := Nat.mul_le_mul (Nat.pow_le_pow_right (n:=10) (by decide) xt) xu
    omega

private theorem start {y k : ℕ} (hy : y < 10^k) : rats y < 2*10^k := by
  have z := (masks hy).1
  let w := y + rev y
  change sortDigits w < _
  by_cases hs : w < 10^k
  · have := (masks hs).2
    omega
  have p : 0 < 10^k := Nat.pow_pos (by decide)
  have l : 10^k ≤ w := by omega
  have u : w < 2 * 10^k := by unfold w;omega
  have d : w / 10^k = 1 := by
    have := (Nat.one_le_div_iff p).mpr l
    have := (Nat.div_lt_iff_lt_mul p).mpr u
    omega
  have h := digit l
  rw [d] at h
  have v : w < 10^(k+1) := by rw [pow_succ];omega
  have e := small (a:=1) v h
  omega

private theorem first {y k : ℕ} (lo : 10^k ≤ y) (up : y < 2*10^k) : rev y % 10 = 1 := by
  have p : 0 < 10^k := Nat.pow_pos (by decide)
  have yl : (Nat.digits 10 y).length = k+1 := by
    have h := (Nat.lt_digits_length_iff ten y).mpr lo
    have v := (Nat.digits_length_le_iff (k:=k+1) ten y).mpr (by rw [pow_succ];omega)
    omega
  have q : y / 10^k = 1 := by
    have := (Nat.one_le_div_iff p).mpr lo
    have := (Nat.div_lt_iff_lt_mul p).mpr up
    omega
  rw [Nat.self_div_pow_eq_ofDigits_drop k y ten] at q
  unfold rev
  cases e : (Nat.digits 10 y).reverse with
  | nil => have := congrArg List.length e; simp [yl] at this
  | cons d l =>
    have len : l.length = k := by
      have := congrArg List.length e
      simpa [yl,eq_comm] using this
    have a : Nat.digits 10 y = l.reverse ++ [d] := by
      simpa using congrArg List.reverse e
    have leq : l.reverse.length = k := by simpa using len
    rw [a,← leq,List.drop_left] at q
    simp [Nat.ofDigits_cons] at q
    simp [Nat.ofDigits_cons,q]

theorem second {y k : ℕ} (up : y < 2*10^k) : rats y < 10^(k+1) := by
  have p : 0 < 10^k := Nat.pow_pos (by decide)
  have ym : y < 10^(k+1) := by rw [pow_succ];omega
  have rv := (masks ym).1
  let w := y + rev y
  change sortDigits w < _
  by_cases short : w < 10^(k+1)
  · exact (masks short).2
  rw [pow_succ] at rv short ⊢
  have big : 10^k ≤ y := by
    by_contra! h
    have := (masks h).1
    unfold w at short
    omega
  have wlim : w < 10^(k+1+1) := by
    rw [pow_succ,pow_succ]
    unfold w
    omega
  have zero : 0 ∈ Nat.digits 10 w := by
    by_cases carry : w < 11*10^k
    · have a : 10^k*10 ≤ w := by omega
      have q : w / 10^k = 10 := by
        have := (Nat.div_lt_iff_lt_mul p).mpr carry
        have := (Nat.le_div_iff_mul_le p).mpr (by rw [Nat.mul_comm];exact a : 10*10^k ≤ w)
        omega
      have e := digit (k:=k) (n:=w) (by omega)
      rw [q] at e
      exact e
    · have h : y % 10 = 9 := by
        have n : y ≠ 0 := by omega
        have t := (Nat.digits_length_le_iff ten y).mpr ym
        rw [Nat.digits_eq_cons_digits_div ten n,List.length_cons] at t
        have v := Nat.pow_le_pow_right (n:=10) (by decide)
          (show (Nat.digits 10 (y/10)).length ≤ k by omega)
        have b := (masks ((Nat.digits_length_le_iff ten (y/10)).mp
          (show (Nat.digits 10 (y/10)).length ≤ k by omega))).1
        by_contra! hu
        have mv := Nat.mul_le_mul v (show y%10 ≤ 8 by omega)
        unfold w rev at carry
        unfold rev at b
        rw [Nat.digits_eq_cons_digits_div ten n,Nat.ofDigits_reverse_cons] at carry
        omega
      have v := first big up
      have eq : w % 10 = 0 := by unfold w;omega
      rw [Nat.digits_eq_cons_digits_div ten (by omega : w ≠ 0),eq]
      simp
  have b := small wlim zero
  simpa [pow_succ] using b

theorem stride (x k i : ℕ) (hx : x < 10^k) :
    rats^[2*i] x < 10^(k+i) ∧ rats^[2*i+1] x < 2*10^(k+i) := by
  induction i with
  | zero => simpa using And.intro hx (start hx)
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have h := second ih.2
    rw [show 2*i+2 = 2*i+1+1 by omega,Function.iterate_succ_apply' rats (2*i+1+1),
      Function.iterate_succ_apply' rats (2*i+1)]
    exact ⟨h,start h⟩

end OMA.S_oeis_a004000
#print axioms OMA.S_oeis_a004000.stride
