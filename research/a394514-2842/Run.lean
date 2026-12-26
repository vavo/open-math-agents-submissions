import Last
open OMA.S_oeis_a394514 A394514F
namespace Departure
def omitted (m : ℕ) := ∀ k, m ∉ terms k

lemma fresh {i j : ℕ} (h : i < j) : term j ∉ terms i := by
  cases j with
  | zero => omega
  | succ n =>
    intro hm
    exact (next_spec (terms n) (inv n).2.2.1).1 (included (by omega : i ≤ n) hm)

lemma link {p x y : ℕ} (hp : 1 < p) (h : p ∣ x) (g : p ∣ y) (hx : 0 < x) :
    1 < x.gcd y :=
  lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd h g))

lemma decline {m p i : ℕ} (hm : omitted m) (pos : 0 < m)
    (hp : 1 < p) (hd : p ∣ m) (hy : p ∣ term (i+1)) (hx : m < term i) :
    m < term (i+2) ∧ term (i+2) < term i := by
  obtain ⟨a,b⟩ := descend (tripleAt i) pos hx (hm _) (link hp hd hy pos)
  refine ⟨lt_of_le_of_ne a ?_,b⟩
  intro he
  have : term (i+2) ∈ terms (i+2) := List.mem_cons_self
  exact hm _ (he.symm ▸ this)

lemma jump {p i j : ℕ} (hp : 1 < p) (hy : p ∣ term (i+1))
    (hj : i+2 < j) (hw : p ∣ term j) (hz : term (i+2) < term j) :
    term i < term j := by
  by_contra! hh
  have hn : term j ≠ term i := fun h => (by omega : j ≠ i) (distinct h)
  have := descend (tripleAt i) (by omega : 0 < term j) (by omega)
    (fresh (by omega : i+1 < j)) (link hp hw hy (by omega))
  omega

theorem interleave {m p i : ℕ} (hm : omitted m) (pos : 0 < m)
    (hp : 1 < p) (hd : p ∣ m) (hx : m < term i) (hy : m < term (i+1))
    (a : p ∣ term (i+1)) (b : p ∣ term (i+2)) (c : p ∣ term (i+3))
    (up : term (i+2) < term (i+3)) :
    term (i+2) < term i ∧ term i < term (i+3) ∧ term (i+3) < term (i+1) :=
  ⟨(decline hm pos hp hd a hx).2,jump hp a (by omega) c up,
    (decline hm pos hp hd b hy).2⟩
end Departure
#print axioms Departure.interleave
