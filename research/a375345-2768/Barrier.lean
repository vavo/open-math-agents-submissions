import Packing
namespace OMA.S_oeis_a375345

def total (n i : ℕ) := b n i + (n-(i+1))

lemma lower {n i : ℕ} (hi : i+1 < n) : 0 < jump n i :=
  Nat.gcd_pos_of_pos_right _ (by omega)

lemma step_total {n i : ℕ} (hi : i+1 < n) :
    total n (i+1) + 1 = total n i + jump n i := by
  unfold total
  rw [step]
  omega

lemma divides (n i) : jump n i ∣ total n i :=
  Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem barrier {i j n B : ℕ} (hij : i ≤ j) (hj : j < n) (lt : total n i < B)
    (hs : ∀ k, i ≤ k → k < j → jump n k ∣ B) : total n j < B := by
  induction j,hij using Nat.le_induction with
  | base => exact lt
  | succ j le ih =>
    have prev := ih (by omega) (fun k a b => hs k a (by omega))
    have dv := Nat.dvd_sub (hs j le (by omega)) (divides n j)
    have bd := Nat.le_of_dvd (by omega : 0 < B - total n j) dv
    have s := step_total hj
    omega

theorem obstruct {i j n : ℕ} (hij : i ≤ j) (hj : j < n) (lt : total n i < total n j) :
    ∃ k, i ≤ k ∧ k < j ∧ ¬ jump n k ∣ total n j - total n i := by
  let D := total n j - total n i
  have pos : 0 < D := by unfold D; omega
  let B := D * (total n i / D + 1)
  have bt : B = total n i - total n i % D + D := by
    unfold B
    rw [Nat.mul_add, Nat.mul_one]
    have dv := Nat.mod_add_div (total n i) D
    omega
  have modlt := Nat.mod_lt (total n i) pos
  have bound : B ≤ total n j := by
    have eq : D = total n j - total n i := rfl
    omega
  by_contra h
  apply Nat.not_lt_of_ge bound
  apply barrier hij hj (by omega)
  intro k le before
  exact dvd_trans (of_not_not (fun bad => h ⟨k,le,before,bad⟩)) (dvd_mul_right D _)

theorem no_repeat {i w n : ℕ} (fin : i+w+w < n)
    (gain : total n i < total n (i+w))
    (rep : ∀ k, i ≤ k → k < i+w → jump n k = jump n (k+w)) : False := by
  have same (k : ℕ) (le : i ≤ k) (hi : k ≤ i+w) :
      total n (k+w) + total n i = total n k + total n (i+w) := by
    induction k,le using Nat.le_induction with
    | base => omega
    | succ k l ih =>
      have s := step_total (n:=n) (i:=k) (by omega)
      have t := step_total (n:=n) (i:=k+w) (by omega)
      rw [Nat.succ_add]
      change total n (k+w+1) + total n i = total n (k+1) + total n (i+w)
      have r := rep k l (by omega)
      have hprev := ih (by omega)
      omega
  obtain ⟨k,l,u,bad⟩ := obstruct (Nat.le_add_right _ _) (by omega) gain
  have eq := same k l u.le
  have dv := divides n (k+w)
  rw [← rep k l u] at dv
  apply bad
  rw [show total n (i+w) - total n i = total n (k+w) - total n k by omega]
  exact Nat.dvd_sub dv (divides n k)
#print axioms barrier
#print axioms obstruct
#print axioms no_repeat
end OMA.S_oeis_a375345
