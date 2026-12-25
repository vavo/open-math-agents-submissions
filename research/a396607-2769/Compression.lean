import Dense
namespace OMA.S_oeis_a396607

def DenseTail (v l : ℕ) :=
  ∀ i, i+2 < l → v.testBit i = true ∨ v.testBit (i+2) = true

theorem forced {a : ℕ → ℕ} {n d t : ℕ}
    (g : IsLeast {v | Eligible a n v} (a n)) (hd : 0 < d)
    (h : Safe a n (window (bitOffset a n) d (2*t)))
    (over : d+2*t < bitLength (a n))
    (E : Finset ℕ)
    (cover : ∀ j < n, bitLength (a j) = d+2*t → DenseTail (a j) (2*t) → j ∈ E) :
    Nat.fib (t+2)^2 ≤ E.card := by
  let P := Fin (Nat.fib (t+2)) × Fin (Nat.fib (t+2))
  have all (x : P) : ∃ j : E, a j = 2^(d+2*t-1)+interlace t x.1.val x.2.val := by
    have sm : interlace t x.1.val x.2.val < 2^(2*t) := Nat.ofBits_lt_two_pow _
    obtain ⟨j,b,r⟩ := skipped g hd h over _ sm
    have c : j ∈ E := by
      apply cover j b
      · rw [r,(low_bits (by omega : 2*t ≤ d+2*t-1) sm).1]
        omega
      · intro i hi
        rw [r,Nat.testBit_two_pow_add_gt (by omega : i < d+2*t-1),
          Nat.testBit_two_pow_add_gt (by omega : i+2 < d+2*t-1)]
        exact dense t _ _ i hi
    exact ⟨⟨j,c⟩,r⟩
  choose f hf using all
  have inj : Function.Injective f := by
    intro x y e
    have eq := hf x
    rw [e,hf y] at eq
    exact interlace_inj t (Nat.add_left_cancel eq.symm)
  simpa [P,pow_two] using Fintype.card_le_of_injective f inj

theorem compress {v L r m : ℕ} (val : v < 2^L) (b : r+m ≤ L)
    (zero : ∀ i, r ≤ i → i < r+m → v.testBit i = false) :
    ∃ y < 2^(L-m), v = y%2^r + 2^(r+m)*(y/2^r) := by
  let low := v%2^r
  let high := v/2^(r+m)
  have lo : low < 2^r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hi : high < 2^(L-(r+m)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel b]
    exact val
  refine ⟨2^r * high + low,?_,?_⟩
  · rw [show L-m = r+(L-(r+m)) by omega, Nat.pow_add]
    have hh := Nat.mul_le_mul_left (2^r) hi
    rw [Nat.mul_succ] at hh
    omega
  · rw [Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt lo,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt lo,Nat.add_comm]
    apply Nat.eq_of_testBit_eq
    intro i
    have bound := Nat.lt_of_lt_of_le lo (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : r ≤ r+m))
    rw [Nat.testBit_two_pow_mul_add _ bound]
    by_cases z : i < r+m
    · rw [if_pos z]
      unfold low
      rw [Nat.testBit_mod_two_pow]
      by_cases u : i < r
      · simp [u]
      · simp [u,zero i (by omega) z]
    · rw [if_neg z]
      unfold high
      rw [Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega)]

#print axioms forced
#print axioms compress
end OMA.S_oeis_a396607
