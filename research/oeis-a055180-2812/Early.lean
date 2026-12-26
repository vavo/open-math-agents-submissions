import Incidence
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
open Finset
namespace OMA.S_oeis_a055180

def senders (x b : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | s+1 => senders x b s ∪ exactly x (b+s)

lemma senders_bound (x b s : ℕ) : (senders x b s).card ≤ reports x b s := by
  induction s with
  | zero => simp [senders,reports]
  | succ s ih =>
    rw [senders, reports]
    exact le_trans (card_union_le ..) (by rw [exact_card]; omega)

theorem early_reports {x b d : ℕ} {A Y times : Finset ℕ}
    (f : Fresh x b) (size : A.card = d) (low : ∀ y ∈ Y, 0 < y ∧ y < 2*d)
    (sent : A ⊆ senders x b (d+1)) :
    (times.filter (fun t => (stage t).count x ∈ Y)).card ≤ d := by
  have big : d ≤ reports x b (d+1) :=
    le_trans (size.ge.trans (card_le_card sent)) (senders_bound x b (d+1))
  have sub : times.filter (fun t => (stage t).count x ∈ Y) ⊆ Ico (b+1) (b+d+1) := by
    intro t ht
    have := low _ (mem_filter.mp ht).2
    rw [mem_Ico]
    by_cases he : t ≤ b
    · have hz := List.count_eq_zero_of_not_mem f.1
      have hi : (stage t).count x ≤ (stage b).count x := nondec x he
      omega
    by_cases hl : b+d+1 ≤ t
    · have hc := age f d
      have hi : (stage (b+d+1)).count x ≤ (stage t).count x := nondec x hl
      omega
    omega
  exact le_trans (card_le_card sub) (by rw [Nat.card_Ico]; omega)
end OMA.S_oeis_a055180
#print axioms OMA.S_oeis_a055180.early_reports
