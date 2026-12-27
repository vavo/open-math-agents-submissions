import Shift

namespace OMA.S_mo_214358

def valid (n i : ℕ) : Prop := 1 ≤ i ∧ i ≤ n

variable {n d : ℕ} {op small : ℕ → ℕ → ℕ}

theorem inside (h : IsBadLaver n op) {x y : ℕ} (hx : valid n x) (hy : valid n y) :
    valid n (op x y) := by
  by_cases e : x = n
  · rwa [e,h.1 y (Finset.mem_Icc.mpr hy)]
  obtain ⟨lo,hi⟩ := above h x hx.1 (lt_of_le_of_ne hx.2 e) y hy.1 hy.2
  exact ⟨le_trans hx.1 lo.le,hi⟩

structure Projection (n d : ℕ) (op small : ℕ → ℕ → ℕ) (r : ℕ → ℕ) : Prop where
  validR : ∀ a, valid n a → valid d (r a)
  hom : ∀ a b, valid n a → valid n b → r (op a b) = small (r a) (r b)
  final : ∀ a, valid n a → n < a+d → n + r a = a+d
  distrib : ∀ a b c, valid d a → valid d b → valid d c →
    small a (small b c) = small (small a b) (small a c)

variable {r : ℕ → ℕ} (h : IsBadLaver n op) (s : IsBadLaver d small)
  (q : Projection n d op small r)

def ordered (n : ℕ) (op : ℕ → ℕ → ℕ) (r : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ a b, valid n a → valid n b → r (op x a) ≤ r (op x b) → op x a ≤ op x b

include h s q
theorem fibre {x y : ℕ} (hx : valid n x) (hy : valid n y) (good : ordered n op r x)
    (late : n < op x y + d) (z : ℕ) (hz : valid n z) :
    op x (op y z) = op (op x y) (op x z) := by
  have xy := inside h hx hy
  have xz := inside h hx hz
  have yz := inside h hy hz
  have eq : r (op x (op y z)) = r (op (op x y) (op x z)) := by
    rw [q.hom _ _ hx yz,q.hom _ _ xy xz,q.hom _ _ hx hy,q.hom _ _ hx hz,q.hom _ _ hy hz]
    exact q.distrib _ _ _ (q.validR x hx) (q.validR y hy) (q.validR z hz)
  by_cases top : op x y = n
  · rw [top,h.1 _ (Finset.mem_Icc.mpr xz)] at eq ⊢
    exact le_antisymm (good _ _ yz hz eq.le) (good _ _ hz yz eq.ge)
  have fw := q.final _ xy late
  have lt : op x y < n := lt_of_le_of_ne xy.2 top
  have right := (above h _ xy.1 lt _ xz.1 xz.2).1
  have left : op x y ≤ op x (op y z) := by
    apply good _ _ hy yz
    rw [eq,q.hom _ _ xy xz]
    have a := q.validR _ xy
    have b := q.validR _ xz
    exact (above s _ a.1 (by omega) _ b.1 b.2).1.le
  have fl := q.final _ (inside h hx yz) (by omega)
  have fr := q.final _ (inside h xy xz) (by omega)
  omega

#print axioms fibre
end OMA.S_mo_214358
