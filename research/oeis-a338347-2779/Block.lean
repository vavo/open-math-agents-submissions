import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
namespace OMA.S_oeis_a338347
def IsValid (s : ℕ → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ Function.Injective s ∧
    ∀ p : ℕ, p.Prime → ∀ i : ℕ, p ∣ s i →
      ∃ a : ℕ, a ≤ i ∧ i ≤ a + 2 ∧ p ∣ s a ∧ p ∣ s (a + 1) ∧ p ∣ s (a + 2) ∧
        (a = 0 ∨ ¬ p ∣ s (a - 1)) ∧ ¬ p ∣ s (a + 3)

/-- `s` is lexicographically earliest among the valid sequences. -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsValid s ∧ ∀ t : ℕ → ℕ, IsValid t → t ≠ s → ∃ i : ℕ, (∀ j < i, t j = s j) ∧ s i < t i


/-- A local comparison, needed only at a debut with 2 mandatory. -/
def Ready (s : ℕ → ℕ) (i F : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → Nat.Coprime t F → t < s (i+1)/2 → ∃ k ≤ i, s k = 2*t

open Finset
variable {s : ℕ → ℕ} {i F r b j N : ℕ}

lemma forced (pr : Nat.Prime r) (valid : Ready s i F)
    (hb : Nat.Coprime b F) (pos : 0 < b*r^j)
    (lt : b*r^j < s (i+1)/2) (early : i ≤ N)
    (miss : ∀ k ≤ N, s k ≠ 2*(b*r^j)) : r ∣ F := by
  by_contra no
  have co := pr.coprime_iff_not_dvd.mpr no
  obtain ⟨k,hk,e⟩ := valid _ pos (hb.mul_left (co.pow_left j)) lt
  exact miss k (Nat.le_trans hk early) e

def smooth (m c : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ c → p ∣ m
noncomputable def options (Q d : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Icc 1 (Q/d) ×ˢ Icc 1 Q).filter fun a => smooth (2*(d*a.1)) a.2

/-- Count all possible predecessor values once a common factor d
is forced into the forbidden product at each selected debut. -/
theorem budget {Q d : ℕ} (J : Finset ℕ) (F c : ℕ → ℕ)
    (inj : Function.Injective s) (hd : 0 < d)
    (bound : ∀ i ∈ J, 0 < F i ∧ F i ≤ Q ∧ 0 < c i ∧ c i ≤ Q)
    (fac : ∀ i ∈ J, s i = 2 * F i * c i)
    (sm : ∀ i ∈ J, smooth (2 * F i) (c i))
    (req : ∀ i ∈ J, d ∣ F i) :
    J.card ≤ (options Q d).card := by
  classical
  have eq (i : ℕ) (hi : i ∈ J) : d * (F i / d) = F i :=
    Nat.mul_div_cancel' (req i hi)
  apply card_le_card_of_injOn (fun i => (F i/d,c i))
  · intro i hi
    obtain ⟨a,b,e,f⟩ := bound i hi
    change (F i / d, c i) ∈ options Q d
    unfold options
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right b⟩,mem_Icc.mpr ⟨e,f⟩⟩,?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd a (req i hi)) hd
    · change smooth (2*(d*(F i/d))) (c i)
      rw [eq i hi]
      exact sm i hi
  · intro i hi k hk h
    have he : F i/d = F k/d := congrArg Prod.fst h
    have hc : c i = c k := congrArg Prod.snd h
    apply inj
    rw [fac i hi,fac k hk, ← eq i hi, ← eq k hk,he,hc]

#print axioms forced
#print axioms budget
end OMA.S_oeis_a338347
