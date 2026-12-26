import Interrupt
open Finset
namespace OMA.S_oeis_a399908
variable {a : ℕ → ℕ → ℕ} {r k h m j : ℕ} {D : Finset ℕ}

lemma clean (g : greedy a) (v : band a r (partialSum a r k) D)
    (ds : ∀ d ∈ D, d < h) (jm : 4*h ≤ j)
    (hm : m < h) (atj : partialSum a r k + h + m = T j)
    (rec : j+1 < a r k) (upper : a r k ≤ j+1+j/4)
    (large : 2*h < a r (k+1)) (un : missing a r (k+1) h) :
    (∃ e ∈ D, e < m ∧ partialSum a r (k+1) + h + e = T (j+1)) ∧
    a r k < a r (k+1) := by
  have st : partialSum a r (k+1) = partialSum a r k + a r k :=
    sum_range_succ _ _
  have vt : band a r (partialSum a r (k+1)) D :=
    fun i hi n hn lb => v i hi n hn (by omega)
  obtain ⟨l,e,he,w⟩ := blocked g vt (by omega : 0 < h) un (by omega)
  have low := ds e he
  have one := Tstep j
  have two := Tstep (j+1)
  have el : l = j+1 := by
    rcases lt_trichotomy l (j+1) with b|b|b
    · have := Tmono.monotone (show l ≤ j by omega)
      omega
    · exact b
    · have := Tmono.monotone (show j+1+1 ≤ l from b)
      omega
  subst l
  refine ⟨⟨e,he,by omega,w⟩,?_⟩
  have ne := (g r (k+1)).1.2.1 k (Nat.lt_succ_self _)
  by_contra! le
  have hu : missing a r k (a r (k+1)) :=
    fun i hi => (g r (k+1)).1.2.1 i (by omega)
  obtain ⟨z,d,hd,eq⟩ := blocked g v (g r (k+1)).1.1 hu (by omega)
  have := ds d hd
  rcases le_or_gt z j with u|u
  · have := Tmono.monotone u; omega
  · have := Tmono.monotone (show j+1 ≤ z from u); omega

#print axioms clean
end OMA.S_oeis_a399908
