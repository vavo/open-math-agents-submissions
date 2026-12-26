import Range
namespace OMA.S_oeis_a399908
variable {a : ℕ → ℕ → ℕ}

theorem barrier (g : greedy a) {r k : ℕ} (rk : r ≤ k) (pos : 0 < k) :
    (k-r)*a r k ≤ k*(k+1+T r+r) := by
  let y := a r k
  have e := Nat.mod_add_div y k
  have m := Nat.mod_lt y pos
  have u : y ≤ k*(y/k+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have z := Nat.mul_le_mul_left k (middle g rk u)
  have l := Nat.mul_le_mul_left r (show k*(y/k) ≤ y by omega)
  rw [Nat.sub_mul]
  change k*y-r*y ≤ _
  change k*y ≤ _ at z
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith

theorem window (g : greedy a) {r k d h : ℕ} (rk : r ≤ k) (pos : 0 < k)
    (lo : r*h < k*d) (hi : k+1+T r+r+d ≤ h) : a r k < h := by
  by_contra! b
  have v := (Nat.mul_le_mul_left (k-r) b).trans (barrier g rk pos)
  rw [Nat.sub_mul] at v
  have w := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add] at w
  omega
#print axioms barrier
#print axioms window
end OMA.S_oeis_a399908
