import Signs
open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1
namespace Signed
variable (a d : ℤ)
lemma precede (ha : 0 ≤ a) {v u : ℤ} (hv : 0 < v) (hu : 0 < u)
    (ne : u ≠ v) (lt : u < follow a d v) (absent : ∀ n, y a d n ≠ u - v) :
    time a d u < time a d v := by
  by_contra! h
  have g := greedy_le a d (time a d v) u hu (by
    intro i hi hiu
    have eq := x_injective a d (hiu.trans (at_time a d ha hu).symm)
    have eq' : i = time a d v := by omega
    exact ne (hiu.symm.trans ((congrArg (x a d) eq').trans (at_time a d ha hv)))) (by
      intro i _;rw [at_time a d ha hv];exact absent i)
  exact lt.not_ge g

theorem signed_coverage (ha : 0 ≤ a) (t : ℤ) (ht : 0 < t) :
    (∃ n, y a d n = t) ∨ ∃ n, y a d n = -t := by
  by_contra! miss
  have inj : Function.Injective (fun n => y a d (n+1)) :=
    fun _ _ h => Nat.succ.inj (y_injective a d h)
  obtain ⟨b,hb⟩ := (((Set.finite_Icc (1:ℤ) t).preimage inj.injOn).image (x a d)).bddAbove
  obtain ⟨i,hi,u,v⟩ := pairs a d ha (max 0 b) t (by omega) ht
  have pi : 0 < i := by omega
  have pt : 0 < i+t := by omega
  have uu : i+t < follow a d i := by
    by_contra! h
    have g : y a d (time a d i+1) ∈ Set.Icc 1 t := by
      rw [diff_time a d ha pi]
      exact ⟨by omega,by omega⟩
    have : i ≤ b := hb ⟨time a d i,g,at_time a d ha pi⟩
    omega
  have l := precede a d ha pi pt (by omega) uu (by
    intro n;rw [show i+t-i=t by omega];exact miss.1 n)
  have r := precede a d ha pt pi (by omega) (by omega) (by
    intro n;rw [show i-(i+t) = -t by omega];exact miss.2 n)
  exact lt_asymm l r
#print axioms signed_coverage
end Signed
