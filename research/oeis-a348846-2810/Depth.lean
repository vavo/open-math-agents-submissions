import Transfer
namespace OMA.R_oeis_a348846_R2
open OMA.S_oeis_a348846 MarkRecord MarkRecord.Event

/-- In a dependency from (p,n) to (q,i), i=p*q*k with
    p<q. The intermediate integer k separates the two ranks. -/
theorem depth_drop {i n p q : ℕ} (hi : 1 < i) (lt : i < n) (hp : p.Prime)
    (pq : p < q) (qi : q ∣ i) (src : greatestPrimeFactor (i/q)=p) :
    (i-1)/(q*q) < (n-1)/(p*p) := by
  have pp := hp.pos
  have qp : 0 < q := by omega
  obtain ⟨k,hk⟩ := (show p ∣ i / q from src ▸ gpf_dvd _)
  have e : q * (p * k) = i := by rw [← hk, Nat.mul_div_cancel' qi]
  have kp : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at e; omega)
  have ge : k ≤ (n-1)/(p*p) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos pp pp)]
    calc k*(p*p) = p*(p*k) := by ring
         _ ≤ q*(p*k) := Nat.mul_le_mul_right _ pq.le
         _ ≤ n-1 := by omega
  refine lt_of_lt_of_le ?_ ge
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos qp qp)]
  calc i-1 < q*(p*k) := by omega
       _ ≤ q*(q*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pq.le)
       _ = k*(q*q) := by ring

def bitEvent (p : ℕ) (bits : ℕ → Bool) (i : ℕ) : Event :=
  if i < 2 then skip else
    let q := greatestPrimeFactor i
    if q = p then
      if greatestPrimeFactor (i / p) = p then special else ordinary
    else if p < q ∧ greatestPrimeFactor (i / q) = p ∧ bits i = false then incoming
    else skip

def solveBits (seed : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => seed n
  | d+1, n =>
    let row := (List.range n).map (bitEvent (greatestPrimeFactor n) (solveBits seed d))
    let v := row.foldl scan init
    decide (v.d = v.peak ∧ (v.peak - v.anchor)%2 = 0)

theorem independent (seed : ℕ → Bool) (d : ℕ) {p n : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hn : 1 < n) (tag : greatestPrimeFactor n=p) (depth : (n-1)/(p*p) < d) :
    solveBits seed d n = true ↔ a n = n := by
  induction d generalizing p n with
  | zero => exact (Nat.not_lt_zero _ depth).elim
  | succ d ih =>
    have rows : (List.range n).map (bitEvent p (solveBits seed d)) =
        (List.range n).map (column p (fun i => a i = i)) := by
      refine List.map_congr_left ?_
      intro i h
      have lt := List.mem_range.mp h
      by_cases small : i < 2
      · simp [column,bitEvent,small]
      have hi : 1 < i := by omega
      by_cases big : p < greatestPrimeFactor i
      · by_cases src : greatestPrimeFactor (i/greatestPrimeFactor i) = p
        · have hq := Nat.prime_of_mem_primeFactors (gpf_mem hi)
          have qo := hq.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
          have drop := depth_drop hi lt hp big (gpf_dvd i) src
          have eq := ih hq qo hi (rfl : greatestPrimeFactor i = _) (by omega)
          have b : solveBits seed d i = false ↔ a i ≠ i := by
            simp [← eq]
          by_cases f : a i = i <;> simp [column,bitEvent,small,b,big,src,f]
        · simp [column,bitEvent,small,src]
      · simp [column,bitEvent,small,big]
    simp only [solveBits,tag,rows,decide_eq_true_eq]
    exact (exact_column hp ho hn tag).symm

#print axioms independent
end OMA.R_oeis_a348846_R2
