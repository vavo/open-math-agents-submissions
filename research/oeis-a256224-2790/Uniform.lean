import Sink
import Mathlib.Tactic.Choose
namespace Entry
open Finset

theorem uniform_sink (S : Finset ℕ) (non : S.Nonempty) (prime : ∀ p ∈ S, Nat.Prime p) :
    ∃ p ∈ S, ∀ q ∈ S, q ≠ p → ∀ K : ℕ, ∃ i ≥ K, separates p q i := by
  classical
  by_contra! fail
  choose! q hq using fail
  have cut (p : ℕ) (hp : p ∈ S) := (hq p hp).2.2
  choose! K hK using cut
  obtain ⟨p,hp,g⟩ := sink_after S non prime (S.sup K)
  obtain ⟨i,hi,ok⟩ := g (q p) (hq p hp).1 (hq p hp).2.1
  exact hK p hp i ((Finset.le_sup hp).trans hi) ok

#print axioms uniform_sink
end Entry
