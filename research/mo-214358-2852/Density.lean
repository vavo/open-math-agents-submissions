import Reset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace OMA.S_mo_214358
open Finset
variable {n K : ℕ} {op : ℕ → ℕ → ℕ}

def hits (op : ℕ → ℕ → ℕ) (n : ℕ) :=
  (((Icc 1 n ×ˢ Icc 1 n) ×ˢ Icc 1 n).filter
      fun t => op t.1.1 (op t.1.2 t.2) = op (op t.1.1 t.1.2) (op t.1.1 t.2))

theorem paired (h : IsBadLaver n op) (U : Finset ℕ) (p : ℕ → ℕ)
    (rows : ∀ i ∈ U, 1 ≤ i ∧ i < n ∧ 1 ≤ p i ∧ p i ≤ n ∧ p i ≤ K ∧ op i (p i) = n) :
    U.card * U.card * n ≤ (hits op n).card * (K*K) := by
  let f := fun t : (ℕ × ℕ) × ℕ =>
    let m := p t.1.1 * p t.1.2
    ((t.1, m * (t.2 / m) + 1), t.2 % m)
  have le : ((U ×ˢ U) ×ˢ range n).card ≤ ((hits op n) ×ˢ range (K*K)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨⟨x,y⟩,t⟩ ht
      obtain ⟨hxy,ht⟩ := mem_product.mp ht
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨ax,bx,cx,dx,ex,rx⟩ := rows x hx
      obtain ⟨ay,by',cy,dy,ey,ry⟩ := rows y hy
      let m := p x * p y
      let q := m * (t/m)
      have modlt := Nat.mod_lt t (show 0 < m from Nat.mul_pos cx cy)
      have qn : q+1 ≤ n := lt_of_le_of_lt (Nat.mul_div_le t m) (mem_range.mp ht)
      have xx : op x (q+1) = x+1 := by
        rw [shift_column h ax bx cx dx rx ((dvd_mul_right (p x) (p y)).trans
          (dvd_mul_right m (t/m))) le_rfl qn,one h ax bx]
      have yy : op y (q+1) = y+1 := by
        rw [shift_column h ay by' cy dy ry ((dvd_mul_left (p y) (p x)).trans
          (dvd_mul_right m (t/m))) le_rfl qn,one h ay by']
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨ax,bx.le⟩,mem_Icc.mpr ⟨ay,by'.le⟩⟩, mem_Icc.mpr ⟨Nat.succ_pos q,qn⟩⟩,?_⟩,
        mem_range.mpr (lt_of_lt_of_le modlt (Nat.mul_le_mul ex ey))⟩
      change op x (op y (q+1)) = op (op x y) (op x (q+1))
      rw [xx,yy,next h ax bx ay by']
    · rintro ⟨⟨x,y⟩,t⟩ _ ⟨⟨a,b⟩,v⟩ _ eq
      simp only [f,Prod.mk.injEq] at eq
      obtain ⟨⟨⟨rfl,rfl⟩,e⟩,rem⟩ := eq
      have h1 := Nat.mod_add_div t (p x*p y)
      have h2 := Nat.mod_add_div v (p x*p y)
      have tv : t = v := by omega
      rw [tv]
  simpa only [card_product,card_range] using le

theorem reset_mass (h : IsBadLaver n op) (U : Finset ℕ)
    (events : ∀ u ∈ U, 1 ≤ u ∧ ∃ x y z w, overlap op n u x y ∧ y ≤ z+1 ∧
      overlap op n u z w ∧ w-x ≤ K+2) :
    U.card * U.card * n ≤ (hits op n).card * (K*K) := by
  classical
  have witnesses : ∀ u, ∃ p, u ∈ U → 1 ≤ u ∧ u < n ∧ 1 ≤ p ∧ p ≤ n ∧ p ≤ K ∧ op u p = n := by
    intro u
    by_cases mem : u ∈ U
    · obtain ⟨pos,x,y,z,w,first,sep,last,span⟩ := events u mem
      have lt := lt_trans first.2.2.1 first.2.2.2.1
      have wn := last.2.1
      obtain ⟨p,hp,le,e⟩ := double_reset h pos first sep last
      exact ⟨p,fun _ => ⟨pos,lt,hp,by omega,by omega,e⟩⟩
    · exact ⟨0,fun m => (mem m).elim⟩
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice witnesses
  exact paired h U p hp

#print axioms reset_mass
end OMA.S_mo_214358
