import Windows
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Bitwise

namespace Rise
open Finset
def popcount (m : ℕ) : ℕ := (Nat.digits 2 m).count 1

-- Binary mask and count lemmas adapted from Cameron-Lyons, A354087 R2.
private theorem count_power (s : ℕ) : popcount (2^s) = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := s) (m := 1) (by decide) (by decide)
  rw [Nat.mul_one] at h
  have one : Nat.digits 2 1 = [1] := by decide
  rw [popcount, h, one, List.count_append, List.count_replicate]
  rfl
private theorem bit_of_mask (S : Finset ℕ) (k : ℕ) :
    (∑ i ∈ S, (2:ℕ)^i).testBit k = true ↔ k ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp

private theorem mask_one_intersection {S : Finset ℕ} {x a : ℕ}
    (one : ∀ k : ℕ, (k ∈ S ∧ x.testBit k = true) ↔ k = a) :
    popcount ((∑ i ∈ S, (2:ℕ)^i) &&& x) = 1 := by
  have h : (∑ i ∈ S, (2:ℕ)^i) &&& x = 2^a := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Bool.and_eq_true, bit_of_mask, Nat.testBit_two_pow, decide_eq_true_eq]
    exact (one k).trans eq_comm
  rw [h, count_power]

def targets (p h y : ℕ) : Finset (ZMod p) :=
  ((Ico 1 h).filter fun j => y.testBit j = true).image (fun j => -((2^j : ℕ) : ZMod p))

theorem descent {p h x y z : ℕ} (hp : p.Prime) (div : p ∣ y) (small : 2^h ≤ x)
    (L : List (Finset (ZMod p))) (zero : ∀ A ∈ L, 0 ∈ A)
    (realize : ∀ a ∈ sums L, ∃ S : Finset ℕ, S ⊆ Ico 1 h ∧
       (∀ i ∈ S, y.testBit i = false) ∧ ((∑ i ∈ S, 2^i : ℕ) : ZMod p) = a)
    (t : (targets p h y).Nonempty)
    (rich : p < 1 + (L.map fun A => A.card - 1).sum + (targets p h y).card)
    (step : ∀ e < z, 0 < e → 2 ∣ e → 1 < e.gcd y → popcount (e &&& y) ≠ 1) :
    z < x := by
  by_contra! bad
  have hit : ¬ Disjoint (sums L) (targets p h y) :=
    fun hd => rich.not_ge (obstruction hp L zero _ t hd)
  obtain ⟨a,ha,ht⟩ := not_disjoint_iff.mp hit
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨hj,on⟩ := mem_filter.mp hj
  obtain ⟨S,sub,off,eq⟩ := realize _ ha
  have fresh : j ∉ S := fun m => by exact Bool.noConfusion (on.symm.trans (off _ m))
  let e := ∑ i ∈ insert j S, 2^i
  have es : e = 2^j + (∑ i ∈ S, 2^i : ℕ) := sum_insert fresh
  have pe : p ∣ e := by
    rw [← ZMod.natCast_eq_zero_iff, es, Nat.cast_add, eq, add_neg_cancel]
  have below : e < 2^h := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro b
    have m : i ∈ Ico 1 h := (insert_subset hj sub) ((bit_of_mask _ _).mp b)
    exact hi.not_gt (mem_Ico.mp m).2
  have even : 2 ∣ e := by
    apply dvd_sum
    intro i hi
    have m := (mem_Ico.mp (insert_subset hj sub hi)).1
    exact dvd_pow_self 2 (by omega)
  have pos : 0 < e := by rw [es]; exact Nat.add_pos_left (Nat.two_pow_pos _) _
  apply step e (below.trans_le (small.trans bad)) pos even
    (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd pe div)))
  apply mask_one_intersection (a := j)
  intro i
  simp only [mem_insert]
  exact ⟨fun ⟨m,b⟩ => m.resolve_right (fun s => by rw [off _ s] at b; contradiction),
    fun h => h.symm ▸ ⟨Or.inl rfl,on⟩⟩

#print axioms descent
end Rise
