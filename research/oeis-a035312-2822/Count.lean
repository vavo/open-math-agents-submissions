import Small
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
namespace OMA.S_oeis_a035312
open Finset
variable {T : ℕ → ℕ → ℕ}

lemma mass (s : Finset ℕ) (hp : ∀ a ∈ s, 0 < a) :
    s.card * (s.card+1) ≤ 2 * ∑ a ∈ s, a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    let b := s.max' hs
    have hb : b ∈ s := s.max'_mem hs
    have bd : s.card ≤ b := by
      have sub : s ⊆ (range (b+1)).erase 0 := by
        intro a ha
        exact mem_erase.mpr ⟨(hp a ha).ne', mem_range.mpr (Nat.lt_succ_of_le (le_max' s a ha))⟩
      simpa [card_erase_of_mem (show 0 ∈ range (b+1) by simp)] using card_le_card sub
    have low := ih (s.erase b) (erase_ssubset hb) (fun a ha => hp a (mem_of_mem_erase ha))
    have card : s.card = (s.erase b).card + 1 := by rw [← card_insert_of_notMem (notMem_erase b s),insert_erase hb]
    have val : (∑ a ∈ s, a) = b + ∑ a ∈ s.erase b, a := (add_sum_erase s (fun a => a) hb).symm
    have id : s.card * (s.card+1) = (s.erase b).card * ((s.erase b).card+1) + 2*s.card := by
      rw [card]; ring
    omega

theorem ledger (h : IsZorach T) {N m H V : ℕ} (pos : 1 ≤ N)
    (tail : ∀ w ≥ N, w ≤ V → Short T m H w ∧ 10*m < T (w-1) 0)
    (v d : ℕ) (top : v ≤ V) (space : N+d*H ≤ v) :
    ∃ s : Finset ℕ, s.card = d ∧ (∀ a ∈ s, ∃ i < v, a = T i 0) ∧
      (∑ a ∈ s, a) ≤ 5*score T v + d*(10*m) := by
  induction d generalizing v with
  | zero => exact ⟨∅,by simp⟩
  | succ d ih =>
    rw [Nat.succ_mul] at space
    obtain ⟨a,b⟩ := tail v (by omega) top
    obtain ⟨u,uv,lag,pay⟩ := dropScore h a (by omega) b
    obtain ⟨s,sz,seen,cost⟩ := ih u (by omega) (by omega)
    have fresh : T (v-1) 0 ∉ s := by
      intro ht
      obtain ⟨i,lt,eq⟩ := seen _ ht
      have e := (h (v-1)).1.2 0 (by omega) i (by omega) 0 (by omega)
      exact e eq
    refine ⟨insert (T (v-1) 0) s, by rw [card_insert_of_notMem fresh,sz],?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨v-1,by omega,rfl⟩
      · obtain ⟨i,hi,eq⟩ := seen _ hz
        exact ⟨i,by omega,eq⟩
    · rw [sum_insert fresh,Nat.succ_mul d (10*m)]
      omega

theorem quadratic (h : IsZorach T) {N m H V : ℕ} (pos : 1 ≤ N)
    (tail : ∀ w ≥ N, w ≤ V → Short T m H w ∧ 10*m < T (w-1) 0)
    (v d : ℕ) (top : v ≤ V) (space : N+d*H ≤ v) :
    d*(d+1) ≤ 10*score T v + 2*(d*(10*m)) := by
  obtain ⟨s,sz,seen,cost⟩ := ledger h pos tail v d top space
  have bound := mass s (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := seen _ hz
    exact (h i).1.1)
  rw [sz] at bound
  omega
#print axioms quadratic
end OMA.S_oeis_a035312
