import Area
namespace OMA.S_oeis_a055190

/-- Only two labels can attain the old high in the specified window. -/
def Window (b m p q : ℕ) : Prop :=
  4 ≤ b ∧ (∀ w, C b w ≤ C b p) ∧
    ∀ w, w ≠ p → w ≠ q → C (b+(m-1)) w < C b p

theorem sync {m b p q : ℕ} (hm : 1 < m)
    (miss : ∀ t, m ∉ written t) (win : Window b m p q) :
    C (b+(m-1)) q = C b p := by
  obtain ⟨h,hv⟩ := recordFresh win.1 win.2.1
  exact shadow h hm rfl (by omega) win.2.2 miss

theorem locked {m b p q : ℕ} (hm : 1 < m)
    (miss : ∀ t, m ∉ written t) (win : Window b m p q)
    {i : ℕ} (hi : b ≤ i) (he : i ≤ b+(m-1)) :
    ∀ w, w ≠ p → C i w < C i p := by
  have eq := sync hm miss win
  have hv := (recordFresh win.1 win.2.1).2
  intro w hw
  have lo : C b p ≤ C i p := mono hi
  have up : C i w ≤ C (b+(m-1)) w := mono he
  by_cases h : w = q
  · subst w
    by_cases early : i = b
    · subst i
      by_cases pos : 0 < C b q
      · have g := growth pos
        have a : C (b+1) q ≤ C (b+(m-1)) q := mono (by omega)
        omega
      · omega
    · have g := growth (show 0 < C b p by omega)
      have a : C (b+1) p ≤ C i p := mono (by omega)
      omega
  · have := win.2.2 w hw h
    omega

theorem shift {m b p q : ℕ} (hm : 1 < m)
    (miss : ∀ t, m ∉ written t) (win : Window b m p q)
    (win' : Window (b+1) m p q) :
    R (b+(m-1)) q = R b p := by
  have eq := sync hm miss win
  have e := sync hm miss win'
  have hv := (recordFresh win.1 win.2.1).2
  rw [show b+1+(m-1)=b+(m-1)+1 by omega,update,update,
    if_pos (by omega : 0 < C (b+(m-1)) q),if_pos (by omega : 0 < C b p)] at e
  omega

#print axioms locked
#print axioms shift
end OMA.S_oeis_a055190

namespace OMA.S_oeis_a055190
theorem uniqueException {a m b p q : ℕ} (ha : 1 < a) (hm : 1 < m)
    (missA : ∀ t, a ∉ written t) (missM : ∀ t, m ∉ written t)
    (win : Window b (max a m) p q) : a = m := by
  have narrow (k : ℕ) (hk : k ≤ max a m) : Window b k p q := by
    refine ⟨win.1,win.2.1,?_⟩
    intro w h g
    exact Nat.lt_of_le_of_lt (mono (by omega)) (win.2.2 w h g)
  have ea := sync ha missA (narrow a (by omega))
  have em := sync hm missM (narrow m (by omega))
  have hv := (recordFresh win.1 win.2.1).2
  rcases Nat.lt_trichotomy a m with h | h | h
  · have g := growth (show 0 < C (b+(a-1)) q by omega)
    have u : C (b+(a-1)+1) q ≤ C (b+(m-1)) q := mono (by omega)
    omega
  · exact h
  · have g := growth (show 0 < C (b+(m-1)) q by omega)
    have u : C (b+(m-1)+1) q ≤ C (b+(a-1)) q := mono (by omega)
    omega

#print axioms uniqueException
end OMA.S_oeis_a055190
