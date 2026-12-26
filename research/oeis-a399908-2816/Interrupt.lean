import Banded
open Finset
namespace OMA.S_oeis_a399908
variable {a : ℕ → ℕ → ℕ} {r k h m j : ℕ} {D : Finset ℕ}

lemma interruptions (g : greedy a) (v : band a r (partialSum a r k) D)
    (ds : ∀ d ∈ D, d < h) (jm : 4*h ≤ j)
    (hm : m < h) (atj : partialSum a r k + h + m = T j)
    (big : 2*h < a r k) (rec : j+1 < a r k)
    (upper : a r k ≤ j+1+j/4)
    (small : a r (k+1) ≤ 2*h) {t : ℕ} (later : k+1 < t)
    (large : 2*h < a r t) (un : missing a r t h) :
    j ≤ 2 * (partialSum a r t - partialSum a r (k+1)) := by
  have hx := (g r (k+1)).1.1
  have hu : missing a r k (a r (k+1)) := fun i hi =>
    (g r (k+1)).1.2.1 i (by omega)
  obtain ⟨d,hd,eq⟩ := aligned g v ds jm hm atj hx small hu big
  have below := ds d hd
  have st (n : ℕ) : partialSum a r (n+1) = partialSum a r n + a r n :=
    sum_range_succ _ _
  have mo : StrictMono (partialSum a r) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [st]
    exact Nat.lt_add_of_pos_right (g r n).1.1
  have p := mo.monotone (show k+2 ≤ t from later)
  rw [st,st] at p
  have vt : band a r (partialSum a r t) D :=
    fun i hi n hn lb => v i hi n hn ((mo.monotone (show k ≤ t by omega)).trans lb)
  obtain ⟨l,e,he,w⟩ := blocked g vt (by omega : 0 < h) un (by omega)
  have low := ds e he
  have one := Tstep j
  have two := Tstep (j+1)
  have up : j+1 < l := Tmono.lt_iff_lt.mp (by omega)
  have last := Tmono.monotone (show j+1+1 ≤ l from up)
  rw [st k]
  omega

#print axioms interruptions
end OMA.S_oeis_a399908
