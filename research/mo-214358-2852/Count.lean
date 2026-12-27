import Project
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace OMA.S_mo_214358
open Finset
variable {n d : ℕ} {op small : ℕ → ℕ → ℕ}

def qualifies (n d : ℕ) (op : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  x < n ∧ (∀ j, valid n j → (op x j - 1)%d + 1 = d → op x j = n) ∧ n < op x y + d

open Classical in
theorem mass (h : IsBadLaver n op) (s : IsBadLaver d small)
    (D : ∀ a b c, valid d a → valid d b → valid d c →
      small a (small b c) = small (small a b) (small a c))
    (hd : 1 ≤ d) (hn : 1 ≤ n) (dvd : d ∣ n) :
    (((Icc 1 n ×ˢ Icc 1 n).filter fun p => qualifies n d op p.1 p.2).card * n) ≤
    (((Icc 1 n ×ˢ Icc 1 n) ×ˢ Icc 1 n).filter
      fun t => op t.1.1 (op t.1.2 t.2) = op (op t.1.1 t.1.2) (op t.1.1 t.2)).card := by
  have q := quotient h s D hd hn dvd
  have card : (Icc 1 n).card = n := by rw [Nat.card_Icc];omega
  let P := (Icc 1 n ×ˢ Icc 1 n).filter fun p => qualifies n d op p.1 p.2
  have e : (P ×ˢ Icc 1 n).card = P.card*n := by rw [card_product,card]
  rw [← e]
  apply card_le_card
  rintro ⟨⟨x,y⟩,z⟩ hmem
  obtain ⟨hp,hz⟩ := mem_product.mp hmem
  obtain ⟨hpair,xn,ex,late⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hpair
  have xx : valid n x := mem_Icc.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hpair,hz⟩,fibre h s q xx (mem_Icc.mp hy)
    (exact_order h s q xx.1 xn ex) late z (mem_Icc.mp hz)⟩

#print axioms mass
end OMA.S_mo_214358
