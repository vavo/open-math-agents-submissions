import Negative

open Pell Pell.Solution₁
namespace PellBarrier

theorem negativeCenter {I J : Type} [Fintype I] [Fintype J]
    (p q m r : ℤ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m)
    (hpq : ¬ IsSquare (p*q)) (u c : I → ℤ) (v d : J → ℤ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hc : ∀ i, lin p (u i) (c i) r < -1)
    (hr : r < 0) (T : ℤ) (hT : 0 < T)
    (hd : ∀ n ≥ T, ∀ j, 0 < lin q (v j) (d j) n) :
    ∃ n, T ≤ n ∧ m ∣ n-r ∧
      (∀ i, Block m (lin p (u i) (c i) n)) ∧
      (∀ j, Block m (lin q (v j) (d j) n)) := by
  let K := m * ∏ i, -lin p (u i) (c i) r
  have kpos : 0 < K := mul_pos hm (Finset.prod_pos fun i _ => by have := hc i; omega)
  let L := K * (T-r)
  have hL : T-r ≤ L := le_mul_of_one_le_left (by omega) (by omega)
  have lpos : 0 < L := by omega
  let R := r+p*L^2
  have hRT : T ≤ R := by
    unfold R
    nlinarith [le_mul_of_one_le_left (sq_nonneg L) (show 1 ≤ p by omega)]
  have hR := hd R hRT
  have ml : m ∣ L := dvd_mul_of_dvd_left (show m ∣ K from dvd_mul_right _ _) _
  let M := m * ∏ j, lin q (v j) (d j) R
  have mpos : 0 < M := mul_pos hm (Finset.prod_pos fun j _ => hR j)
  obtain ⟨a,ha,hy⟩ := exists_pos_of_not_isSquare
    (mul_pos (mul_pos hp hq) (sq_pos_of_pos mpos)) (inflate hpq mpos)
  have hx : 0 < a.x := by omega
  let n := r+p*(L*a.x)^2
  have hn : R ≤ n := add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lpos.le (le_mul_of_one_le_right lpos.le (by omega : 1 ≤ a.x)) 2) hp.le) _
  refine ⟨n,hRT.trans hn,?_,?_,?_⟩
  · unfold n
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left ml _) (by decide : 2 ≠ 0)) _
  · intro i
    rw [show lin p (u i) (c i) n = -(-lin p (u i) (c i) r) + (L*(p*u i*a.x))^2 by
      unfold lin n; ring]
    apply negativeBlock (by have := hc i; omega) hm (mul_pos lpos (mul_pos (mul_pos hp (hu i)) hx))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left m (Finset.dvd_prod_of_mem
      (fun j => -lin p (u j) (c j) r) (Finset.mem_univ i))) _) _
  · intro j
    rw [show lin q (v j) (d j) n = lin q (v j) (d j) R + (M*(p*q*v j*L*a.y))^2 by
      unfold lin n R; rw [mul_pow L a.x, a.prop_x]; ring]
    apply blockAt (hR j) hm (mul_pos mpos (mul_pos (mul_pos (mul_pos (mul_pos hp hq) (hv j)) lpos) hy))
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left m (Finset.dvd_prod_of_mem
      (fun i => lin q (v i) (d i) R) (Finset.mem_univ j))) _

#print axioms negativeCenter
end PellBarrier

namespace PellBarrier

def Reject (P : ℤ → ℤ → ℤ → Prop) (r m : ℤ) : Prop :=
  ∀ n x y, m ∣ n-r → (m ∣ x-1 ∨ m ∣ x+1) → m ∣ y → ¬ P n x y

def Hit {I : Type} (p : ℤ) (u c : I → ℤ) (P : I → ℤ → ℤ → ℤ → Prop) (n : ℤ) : Prop :=
  ∃ i x y, x^2 - lin p (u i) (c i) n * y^2 = 1 ∧ P i n x y

theorem miss {I J : Type} [Fintype I] [Fintype J]
    (p q m r : ℤ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m)
    (hpq : ¬ IsSquare (p*q)) (u c : I → ℤ) (v d : J → ℤ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hc : ∀ i, lin p (u i) (c i) r < -1)
    (hr : r < 0) (T : ℤ) (hT : 0 < T)
    (hd : ∀ n ≥ T, ∀ j, 0 < lin q (v j) (d j) n)
    (P : I → ℤ → ℤ → ℤ → Prop) (Q : J → ℤ → ℤ → ℤ → Prop)
    (hP : ∀ i, Reject (P i) r m) (hQ : ∀ j, Reject (Q j) r m) :
    ∃ n ≥ T, ¬ (Hit p u c P n ∨ Hit q v d Q n) := by
  obtain ⟨n, hn, hnr, h₁, h₂⟩ :=
    negativeCenter p q m r hp hq hm hpq u c v d hu hv hc hr T hT hd
  refine ⟨n, hn, ?_⟩
  rintro (⟨i,x,y,e,a⟩|⟨j,x,y,e,a⟩)
  · exact hP i n x y hnr (h₁ i x y e).1 (h₁ i x y e).2 a
  · exact hQ j n x y hnr (h₂ j x y e).1 (h₂ j x y e).2 a

#print axioms miss
end PellBarrier
