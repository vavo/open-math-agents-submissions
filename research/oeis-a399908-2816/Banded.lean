import Base
open Finset
namespace OMA.S_oeis_a399908

def T (j : ℕ) := ∑ i ∈ range j, (i+1)
lemma Tstep (j : ℕ) : T (j+1) = T j + (j+1) := sum_range_succ _ _
lemma Tmono : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [Tstep]
  omega

variable {a : ℕ → ℕ → ℕ} {r k h m j : ℕ} {D : Finset ℕ}
def band (a : ℕ → ℕ → ℕ) (r A : ℕ) (D : Finset ℕ) : Prop :=
  ∀ i < r, ∀ n, 0 < n → A ≤ partialSum a i n →
    ∃ l d, d ∈ D ∧ partialSum a i n + d = T l

def missing (a : ℕ → ℕ → ℕ) (r k x : ℕ) := ∀ i < k, a r i ≠ x

lemma blocked (g : greedy a) (v : band a r (partialSum a r k) D)
    {x : ℕ} (hx : 0 < x) (hu : missing a r k x) (sm : x < a r k) :
    ∃ l d, d ∈ D ∧ partialSum a r k + x + d = T l := by
  by_contra! bad
  apply sm.not_ge
  apply (g r k).2
  refine ⟨hx,hu,?_⟩
  intro i hi n hn eq
  obtain ⟨l,d,hd,f⟩ := v i hi n hn (by omega)
  exact bad l d hd (eq ▸ f)

lemma aligned (g : greedy a) (v : band a r (partialSum a r k) D)
    (ds : ∀ d ∈ D, d < h) (jm : 4*h ≤ j)
    (hm : m < h) (atj : partialSum a r k + h + m = T j)
    {x : ℕ} (hx : 0 < x) (xs : x ≤ 2*h) (hu : missing a r k x)
    (big : 2*h < a r k) :
    ∃ d ∈ D, x+d = h+m := by
  obtain ⟨l,d,hd,eq⟩ := blocked g v hx hu (by omega)
  have small := ds d hd
  refine ⟨d,hd,?_⟩
  rcases lt_trichotomy j l with b|b|b
  · have t := Tmono.monotone (show j+1 ≤ l from b)
    rw [Tstep] at t
    omega
  · subst l; omega
  · have t := Tmono.monotone (show l ≤ j-1 by omega)
    have z : T j = T (j-1) + j := by
      simpa [show j-1+1=j by omega] using Tstep (j-1)
    omega

#print axioms aligned
end OMA.S_oeis_a399908
