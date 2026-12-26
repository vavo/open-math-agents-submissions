import Run
open OMA.S_oeis_a394514 A394514F
namespace Departure

lemma adjacent (k : ℕ) : 1 < Nat.gcd (term (k+1)) (term k) := by
  let L := terms k
  let q := L.getD 0 0
  let p := L.getD 1 0
  have hq : 2 ≤ q := (inv k).2.2.1
  change 1 < Nat.gcd (OMA.S_oeis_a394514.next L) q
  unfold OMA.S_oeis_a394514.next
  simp only
  split_ifs with hg
  · exact (Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m q) rfl hg).2.2
  · have hn : ({m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty := by
      refine ⟨q * (p + L.sum + 1), ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le (by omega : p < p + L.sum + 1) (Nat.le_mul_of_pos_left _ (by omega))
      · intro hm
        have := List.le_sum_of_mem hm
        have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [Nat.gcd_mul_right_left]; omega
    exact (Nat.sInf_mem hn).2.2

theorem echo {i h j q : ℕ} (old : ∀ n ∈ terms (i+1), n ≤ h)
    (hp : q.Prime) (eq : term (i+1) = q) (hj : 1 < j)
    (top : term (i+2) = j*q) (gap : h+2*j < j*q) :
    term (i+3) ≤ h+j ∧
    ∃ d, 1 < d ∧ d ∣ j ∧ d ∣ term (i+3) ∧
      term (i+4) < j*q ∧ j*q ≤ term (i+4)+d := by
  have qh : q ≤ h := eq ▸ old _ (show term (i+1) ∈ terms (i+1) from List.mem_cons_self)
  have ih := old _ (present i)
  have bounded : ∀ v ∈ terms (i+2), v ≠ j*q → v ≤ h := by
    intro v hv hn
    change v ∈ term (i+2) :: terms (i+1) at hv
    exact old _ ((List.mem_cons.mp hv).resolve_left (by omega))
  have small : term (i+3) ≤ h+j := by
    by_contra! big
    let v := j*(h/j+1)
    have bounds : h < v ∧ v ≤ h+j := by
      have := Nat.mod_add_div h j
      have := Nat.mod_lt h (by omega : 0 < j)
      unfold v
      rw [Nat.mul_add,Nat.mul_one];omega
    have dv : j ∣ term (i+2) := top.symm ▸ dvd_mul_right j q
    have hv := clear (x:=term (i+1)) (y:=term (i+2)) (z:=term (i+3)) (tripleAt (i+1)) (by omega) (by omega : 0 < v) (by omega)
      (link hj (dvd_mul_right j (h/j+1)) dv (by omega)) (present (i+1))
    have := bounded _ hv (by omega)
    omega
  have pos : 2 ≤ term (i+3) := (inv _).2.2.1
  have nq : ¬ q ∣ term (i+3) := by
    intro hx
    have dv : q ∣ term (i+1) := by rw [eq]
    have := clear (tripleAt i) (by omega) (by omega : 0 < term (i+3)) (by omega)
      (link hp.one_lt hx dv (by omega)) (present i)
    exact fresh (by omega : i+1 < i+3) this
  let g := Nat.gcd (term (i+3)) (term (i+2))
  have hg : 1 < g := adjacent (i+2)
  let d := g.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have dp := hd.one_lt
  have dx : d ∣ term (i+3) := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
  have dz : d ∣ j*q := top ▸ dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  have dj : d ∣ j := (hd.dvd_mul.mp dz).resolve_right fun b =>
    nq ((hp.eq_one_or_self_of_dvd _ b).resolve_left (by omega) ▸ dx)
  have := Nat.le_of_dvd (by omega : 0 < j) dj
  have hv : j*q-d ∉ terms (i+3) := by
    intro hv
    change j*q-d ∈ term (i+3) :: terms (i+2) at hv
    have := bounded _ ((List.mem_cons.mp hv).resolve_left (by omega)) (by omega)
    omega
  have := descend (x:=term (i+2)) (y:=term (i+3)) (z:=term (i+4)) (tripleAt (i+2)) (by omega : 0 < j*q-d) (by omega) hv
    (link dp (Nat.dvd_sub dz (dvd_refl _)) dx (by omega))
  exact ⟨small,d,dp,dj,dx,by omega,by omega⟩
end Departure
#print axioms Departure.echo
