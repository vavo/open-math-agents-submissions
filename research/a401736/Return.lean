import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/- A401736. Definition from the upstream statement, and square avoidance and
symmetry from lefttosolve2/open-math-agents, reductions/oeis-a401736.R1.lean. -/
namespace OMA.S_oeis_a401736

open Function
open scoped Classical

noncomputable def color (x y : ℕ) : ℕ :=
  sInf {c : ℕ | ∀ d : ℕ, ∀ _hd : 0 < d ∧ d ≤ x ∧ d ≤ y,
    ¬ (color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c)}
termination_by x + y
decreasing_by all_goals omega

/-- The set of admissible colours at `(x, y)` is never empty. -/
theorem admissible_nonempty (x y : ℕ) :
    {c : ℕ | ∀ d : ℕ, ∀ _hd : 0 < d ∧ d ≤ x ∧ d ≤ y,
      ¬ (color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c)}.Nonempty := by
  refine ⟨(Finset.range (x + 1)).sup (fun d => color (x - d) y) + 1, ?_⟩
  intro d hd h
  have hle : color (x - d) y ≤ (Finset.range (x + 1)).sup (fun d => color (x - d) y) :=
    Finset.le_sup (f := fun d => color (x - d) y) (Finset.mem_range.2 (by omega))
  omega

/-- The greedy colouring has no monochromatic square: the colour of the upper right corner
differs from the common colour of the three other corners. -/
theorem color_spec (x y d : ℕ) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    ¬ (color (x - d) y = color x y ∧ color x (y - d) = color x y ∧
      color (x - d) (y - d) = color x y) := by
  have h := Nat.sInf_mem (admissible_nonempty x y)
  rw [← color.eq_1 x y] at h
  exact h d ⟨hd, hx, hy⟩

/-- The colouring is symmetric in its two coordinates. -/
theorem color_symm_aux : ∀ s x y : ℕ, x + y ≤ s → color x y = color y x := by
  intro s
  induction s with
  | zero =>
    intro x y h
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    rw [hx, hy]
  | succ s ih =>
    intro x y h
    rw [color.eq_1 x y, color.eq_1 y x]
    congr 1
    ext c
    constructor
    · intro hc d hd
      have key := hc d ⟨hd.1, hd.2.2, hd.2.1⟩
      rw [ih (x - d) y (by omega), ih x (y - d) (by omega),
        ih (x - d) (y - d) (by omega)] at key
      tauto
    · intro hc d hd
      have key := hc d ⟨hd.1, hd.2.2, hd.2.1⟩
      rw [ih (y - d) x (by omega), ih y (x - d) (by omega),
        ih (y - d) (x - d) (by omega)] at key
      tauto

theorem color_symm (x y : ℕ) : color x y = color y x :=
  color_symm_aux (x + y) x y le_rfl

/-- A colour below `color x y` is forbidden by some square with upper right corner `(x, y)`. -/
theorem color_witness (x y c : ℕ) (hc : c < color x y) :
    ∃ d : ℕ, 0 < d ∧ d ≤ x ∧ d ≤ y ∧
      color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c := by
  by_contra hcon
  have hmem : c ∈ {c : ℕ | ∀ d : ℕ, ∀ _hd : 0 < d ∧ d ≤ x ∧ d ≤ y,
      ¬ (color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c)} := by
    intro d hd h
    exact hcon ⟨d, hd.1, hd.2.1, hd.2.2, h.1, h.2.1, h.2.2⟩
  have hle := Nat.sInf_le hmem
  rw [← color.eq_1 x y] at hle
  omega
/-- Distinct colours below `color x y` are forbidden by squares of distinct sides, so
`color x y ≤ min x y`. -/
theorem color_le_min (x y : ℕ) : color x y ≤ min x y := by
  by_contra hcon
  have hlt : min x y < color x y := by omega
  have hw : ∀ c : ℕ, c < color x y → ∃ d : ℕ, 0 < d ∧ d ≤ x ∧ d ≤ y ∧
      color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c :=
    fun c hc => color_witness x y c hc
  choose! f hf using hw
  have hmaps : Set.MapsTo f (Finset.range (color x y) : Set ℕ)
      (Finset.Icc 1 (min x y) : Set ℕ) := by
    intro c hc
    have hc' : c < color x y := Finset.mem_range.1 hc
    have h := hf c hc'
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h.1, le_min h.2.1 h.2.2.1⟩)
  have hcard : (Finset.Icc 1 (min x y)).card < (Finset.range (color x y)).card := by
    rw [Nat.card_Icc, Finset.card_range]
    omega
  obtain ⟨c₁, h₁, c₂, h₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have e₁ := (hf c₁ (Finset.mem_range.1 h₁)).2.2.2.1
  have e₂ := (hf c₂ (Finset.mem_range.1 h₂)).2.2.2.1
  rw [heq] at e₁
  exact hne (e₁.symm.trans e₂)
/-- Every value of a finite-valued function on a suitable progression
occurs in every subprogression. -/
theorem stable {α : Type} [Fintype α] (f : ℕ → α) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i b p : ℕ, 0 < p →
      ∃ n : ℕ, f (a + d * (b + p * n)) = f (a + d * i) := by
  let values (a d : ℕ) := Finset.univ.filter fun x : α => ∃ i, f (a + d * i) = x
  have mem (a d : ℕ) (x : α) : x ∈ values a d ↔ ∃ i, f (a + d * i) = x := by
    simp [values]
  let P (k : ℕ) := ∃ a d, 0 < d ∧ (values a d).card = k
  have hp : ∃ k, P k := ⟨_, 0, 1, by decide, rfl⟩
  obtain ⟨a, d, hd, hv⟩ := Nat.find_spec hp
  refine ⟨a, d, hd, ?_⟩
  intro i b p hpos
  have sub : values (a + d*b) (d*p) ⊆ values a d := by
    intro x hx
    obtain ⟨n, rfl⟩ := (mem _ _ _).mp hx
    exact (mem _ _ _).mpr ⟨b+p*n, by ring_nf⟩
  have hle := Nat.find_min' hp (show P (values (a + d*b) (d*p)).card from
    ⟨_, _, Nat.mul_pos hd hpos, rfl⟩)
  rw [← hv] at hle
  have heq := Finset.eq_of_subset_of_card_le sub hle
  have hi := (mem a d (f (a + d*i))).mpr ⟨i, rfl⟩
  rw [← heq] at hi
  obtain ⟨n, hn⟩ := (mem _ _ _).mp hi
  exact ⟨n, by rw [← hn]; ring_nf⟩

/-- For rows through r, two identical length r+1 blocks force identical tails. -/
theorem propagate (r u v : ℕ)
    (same : ∀ x k : ℕ, x ≤ r → k ≤ r → color x (u+k) = color x (v+k))
    (x k : ℕ) (hx : x ≤ r) : color x (u+k) = color x (v+k) := by
  by_cases hk : k ≤ r
  · exact same x k hx hk
  rw [color.eq_1 x (u+k), color.eq_1 x (v+k)]
  congr 1
  ext c
  have step (d : ℕ) (hd : 0 < d) (dx : d ≤ x) :
      color (x-d) (u+k) = color (x-d) (v+k) ∧
      color x (u+k-d) = color x (v+k-d) ∧
      color (x-d) (u+k-d) = color (x-d) (v+k-d) := by
    rw [Nat.add_sub_assoc (by omega : d ≤ k), Nat.add_sub_assoc (by omega : d ≤ k)]
    exact ⟨propagate r u v same (x-d) k (by omega),
      propagate r u v same x (k-d) hx, propagate r u v same (x-d) (k-d) (by omega)⟩
  constructor
  · intro h d hd
    obtain ⟨e, f, g⟩ := step d hd.1 hd.2.1
    rw [← e, ← f, ← g]
    exact h d ⟨hd.1, hd.2.1, by omega⟩
  · intro h d hd
    obtain ⟨e, f, g⟩ := step d hd.1 hd.2.1
    rw [e, f, g]
    exact h d ⟨hd.1, hd.2.1, by omega⟩
termination_by x + k
decreasing_by all_goals omega

theorem periodic_rows (r : ℕ) :
    ∃ u p : ℕ, 0 < p ∧ ∀ x y : ℕ, x ≤ r → u ≤ y →
      ∀ n : ℕ, color x (y + p*n) = color x y := by
  let block (u : ℕ) (x k : Fin (r+1)) : Fin (r+1) :=
    ⟨color x (u+k), by have := color_le_min x (u+k); omega⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite block
  have : ∃ u v, u < v ∧ block u = block v := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨u,v,hlt,he⟩ := this
  have same (x k : ℕ) (hx : x ≤ r) (hk : k ≤ r) :
      color x (u+k) = color x (v+k) :=
    congrArg Fin.val (congrFun (congrFun he ⟨x,by omega⟩) ⟨k,by omega⟩)
  refine ⟨u,v-u,by omega,?_⟩
  intro x y hx hy n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← ih]
    have hh := propagate r u v same x (y + (v-u)*n - u) hx
    rw [show u+(y+(v-u)*n-u) = y+(v-u)*n by omega,
        show v+(y+(v-u)*n-u) = y+((v-u)*n+(v-u)) by omega] at hh
    exact hh.symm

/-- An earlier diagonal match excludes its colour at the later endpoint. -/
theorem exclude (r y : ℕ) (lt : r < y) (e : color r y = color r r) :
    color y y ≠ color r r := by
  intro he
  have h := color_spec y y (y-r) (by omega) (by omega) (by omega)
  rw [show y-(y-r)=r by omega, color_symm y r, e, he] at h
  exact h ⟨rfl,rfl,rfl⟩

/-- If the diagonal is bounded then on one progression, for all offsets
through K simultaneously, each colour exhibited at that offset eventually
loses every fixed finite prefix of matching rows. -/
theorem escape {B : ℕ} (bound : ∀ n, color n n ≤ B) (K : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N : ℕ, ∀ i j h r : ℕ,
      N ≤ j → h ≤ K → r ≤ M →
      color (a+d*i+h) (a+d*i+h) = color r r →
      color r (a+d*j+h) ≠ color r r := by
  let w (n : ℕ) (h : Fin (K+1)) : Fin (B+1) :=
    ⟨color (n+h) (n+h), Nat.lt_succ_of_le (bound _)⟩
  obtain ⟨a,d,hd,hs⟩ := stable w
  refine ⟨a,d,hd,?_⟩
  intro M
  obtain ⟨u,p,hp,per⟩ := periodic_rows M
  refine ⟨u+M+1,?_⟩
  intro i j h r hj hh hr he hit
  have hj' : j ≤ d*j := Nat.le_mul_of_pos_left j hd
  obtain ⟨n,hn⟩ := hs i j p hp
  have hval : color (a+d*(j+p*n)+h) (a+d*(j+p*n)+h) = color r r :=
    (congrArg Fin.val (congrFun hn ⟨h,by omega⟩)).trans he
  have shift : a+d*(j+p*n)+h = a+d*j+h+p*(d*n) := by ring
  rw [shift] at hval
  exact exclude r _ (by omega) ((per r (a+d*j+h) hr (by omega) (d*n)).trans hit) hval

/-- A sufficient condition. Each progression has a point within K places
of a row that revisits its diagonal colour on a multiple of its own period. -/
theorem unbounded_of_returns (K : ℕ)
    (returns : ∀ a d : ℕ, 0 < d → ∃ i h : ℕ, h ≤ K ∧
      ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
        color (a+d*i+h) (a+d*j+h) = color (a+d*i+h) (a+d*i+h)) :
    ∀ c : ℕ, ∃ n : ℕ, c < color n n := by
  intro c
  by_contra fail
  have bound (n : ℕ) : color n n ≤ c :=
    Nat.le_of_not_gt fun h => fail ⟨n,h⟩
  obtain ⟨a,d,hd,he⟩ := escape bound K
  obtain ⟨i,h,hh,hit⟩ := returns a d hd
  obtain ⟨N,hN⟩ := he (a+d*i+h)
  obtain ⟨j,hj,e⟩ := hit N
  exact hN i j h _ hj hh le_rfl rfl e

/-- The periodic tail of row r agrees with D(r) at phase r. -/
def Returns (r : ℕ) : Prop :=
  ∃ p m : ℕ, 0 < p ∧ ∀ t : ℕ, m ≤ t → color r (r+p*t) = color r r

/-- It suffices that arbitrarily long intervals have bounded gaps between
returning rows. No lower bound on their global density is needed. -/
theorem unbounded_of_piecewise (K : ℕ)
    (many : ∀ L : ℕ, ∃ x : ℕ, ∀ y : ℕ, x ≤ y → y ≤ x+L →
      ∃ h : ℕ, h ≤ K ∧ Returns (y+h)) :
    ∀ c : ℕ, ∃ n : ℕ, c < color n n := by
  apply unbounded_of_returns K
  intro a d hd
  obtain ⟨x,hx⟩ := many (a+d)
  let i := x/d+1
  have lo : x ≤ a+d*i := by
    have := Nat.mod_add_div x d
    have := Nat.mod_lt x hd
    dsimp [i]
    rw [Nat.mul_succ]
    omega
  have hi : a+d*i ≤ x+(a+d) := by
    dsimp [i]
    rw [Nat.mul_succ]
    have := Nat.mod_add_div x d
    omega
  obtain ⟨h,hh,p,m,hp,hit⟩ := hx _ lo hi
  refine ⟨i,h,hh,?_⟩
  intro N
  have h₁ := Nat.le_mul_of_pos_left (m+N) hp
  have h₂ := Nat.le_mul_of_pos_left (m+N) hd
  refine ⟨i+p*(m+N),(Nat.le_add_left N m).trans (h₁.trans (Nat.le_add_left _ i)),?_⟩
  rw [show a+d*(i+p*(m+N))+h = a+d*i+h+p*(d*(m+N)) by ring]
  exact hit _ (by omega)

#print axioms periodic_rows
#print axioms escape
#print axioms unbounded_of_returns
#print axioms unbounded_of_piecewise

end OMA.S_oeis_a401736
