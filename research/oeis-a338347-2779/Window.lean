import Block
namespace OMA.S_oeis_a338347
open Finset

/-- J uses predecessor indices, so the first post-triple slot is i+4.
A slow route pays a distinct small term there. A fast route must
supply a forbidden divisor from the previous term. -/
theorem window {s : ℕ → ℕ} (hs : IsLexEarliest s)
    (J : Finset ℕ) (F c : ℕ → ℕ) {N Q r b j : ℕ}
    (pr : Nat.Prime r) (pos : 0 < b*r^j)
    (large : ∀ i ∈ J, i+4 ≤ N ∧ b*r^j < s (i+1)/2)
    (route : ∀ i ∈ J,
      (∀ k ≤ N, s k ≠ 2*(b*r^j)) →
      s (i+4) < 2*(b*r^j) ∨
      (Ready s i (F i) ∧ Nat.Coprime b (F i) ∧
       0 < F i ∧ F i ≤ Q ∧ 0 < c i ∧ c i ≤ Q ∧
       s i = 2 * F i * c i ∧ smooth (2 * F i) (c i)))
    (many : 2*(b*r^j) + (options Q r).card ≤ J.card) :
    ∃ k ≤ N, s k = 2*(b*r^j) := by
  classical
  by_contra! miss
  let T := 2*(b*r^j)
  let A := J.filter fun i => s (i+4) < T
  have ha : A.card < T := by
    have hb : A.card ≤ (Ico 1 T).card := by
      apply card_le_card_of_injOn (fun i => s (i+4))
      · intro i hi
        exact mem_Ico.mpr ⟨hs.1.1 _,(mem_filter.mp hi).2⟩
      · intro i _ k _ eq
        exact Nat.add_right_cancel (hs.1.2.1 eq)
    rw [Nat.card_Ico] at hb
    have ht : 0 < T := Nat.mul_pos (by decide) pos
    omega
  have data (i : ℕ) (hi : i ∈ J \ A) := by
    obtain ⟨hj,hna⟩ := mem_sdiff.mp hi
    exact (route i hj miss).resolve_left (fun h => hna (mem_filter.mpr ⟨hj,h⟩))
  have bound : (J \ A).card ≤ (options Q r).card := by
    apply budget _ F c hs.1.2.1 pr.pos
    · intro i hi
      obtain ⟨_,_,a,b,c,d,_⟩ := data i hi
      exact ⟨a,b,c,d⟩
    · exact fun i hi => (data i hi).2.2.2.2.2.2.1
    · exact fun i hi => (data i hi).2.2.2.2.2.2.2
    · intro i hi
      obtain ⟨ready,co,_⟩ := data i hi
      obtain ⟨early,lt⟩ := large i (mem_sdiff.mp hi).1
      exact forced pr ready co pos lt (by omega : i ≤ N) miss
  have diff := card_sdiff_add_card_eq_card (show A ⊆ J from filter_subset _ _)
  change T + _ ≤ J.card at many
  omega

#print axioms window
end OMA.S_oeis_a338347
