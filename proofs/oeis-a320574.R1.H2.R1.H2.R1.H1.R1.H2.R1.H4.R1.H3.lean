import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/297575
-- and the exchange proofs #297326, #296973 and the merged 401–650 step.
-- The even-order argument uses 399 blocks, ending each full block two
-- below the next start. The new row bounds use 1024-site prefix cuts.
noncomputable section
namespace OMAHalfTurnPrice

open Finset

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

end OMAHalfTurnPrice
end

noncomputable section
namespace H1Exceptional
def gap {n : Nat} (u v : Fin n) : Nat :=
  (u.val - v.val) + (v.val - u.val)
end H1Exceptional
end

noncomputable section
namespace H1LongRows
open H1Exceptional Finset

def colLeg {n : ℕ} (p : Fin n → Fin n) (g : ℕ) (i : Fin (n-g)) : ℕ :=
  gap (p ⟨i.val, by have := i.isLt; omega⟩)
      (p ⟨i.val+g, by have := i.isLt; omega⟩)

theorem in_row_image {n g : ℕ} (p : Fin n → Fin n) (r s : Fin n)
    (hg : gap r s = g) :
    gap (p r) (p s) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
  have sorted (u v : Fin n) (hu : u.val ≤ v.val) (h : gap u v = g) :
      gap (p u) (p v) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    have eq : u.val + g = v.val := by unfold gap at h; omega
    let i : Fin (n-g) := ⟨u.val, by have := v.isLt; omega⟩
    refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
    unfold colLeg
    congr 2
    exact Fin.ext eq
  by_cases order : r.val ≤ s.val
  · exact sorted r s order hg
  · simpa only [gap, Nat.add_comm] using
      sorted s r (by omega) (by simpa only [gap, Nat.add_comm] using hg)

/-- Each old protected length can be charged to one of the n-g actual
row pairs of gap g, even when its original witness had column gap g. -/
theorem old_capacity {n g : ℕ} (p : Fin n → Fin n) (inv : ∀ i, p (p i) = i)
    (B : Finset ℕ)
    (protectedLeg : ∀ b ∈ B, ∀ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2 →
      (gap u v = g ∧ gap (p u) (p v) = b) ∨
      (gap u v = b ∧ gap (p u) (p v) = g))
    (old : ∀ b ∈ B, ∃ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2) :
    B.card ≤ n-g := by
  classical
  have sub : B ⊆ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    intro b hb
    obtain ⟨u,v,eq⟩ := old b hb
    rcases protectedLeg b hb u v eq with ⟨h,k⟩ | ⟨h,k⟩
    · simpa only [k] using in_row_image p u v h
    · simpa only [inv, h] using in_row_image p (p u) (p v) k
  simpa using (card_le_card sub).trans card_image_le


/-- A half-turn identifies the row pair starting at i with the one
starting at n-g-1-i. This also applies to columns of the inverse board. -/
theorem halfturn_row_capacity {n g : ℕ} (p : Fin n → Fin n)
    (turn : ∀ u v : Fin n, u.val + v.val + 1 = n →
      (p u).val + (p v).val + 1 = n) :
    ((univ : Finset (Fin (n-g))).image (colLeg p g)).card ≤ (n-g+1)/2 := by
  classical
  let m := (n-g+1)/2
  let first (i : Fin m) : Fin (n-g) := ⟨i.val, by have := i.isLt; dsimp [m] at *; omega⟩
  have sub : (univ : Finset (Fin (n-g))).image (colLeg p g) ⊆
      (univ : Finset (Fin m)).image (fun i => colLeg p g (first i)) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    by_cases h : i.val < m
    · exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
    · have hi := i.isLt
      let j : Fin m := ⟨n-g-1-i.val, by dsimp [m] at *; omega⟩
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      have hj : (first j).val + i.val + g + 1 = n := by dsimp [first,j]; omega
      let u : Fin n := ⟨i.val, by omega⟩
      let v : Fin n := ⟨i.val+g, by omega⟩
      let x : Fin n := ⟨(first j).val, by omega⟩
      let y : Fin n := ⟨(first j).val+g, by omega⟩
      have ux := turn u y (by dsimp [u,y]; omega)
      have vx := turn v x (by dsimp [v,x]; omega)
      change gap (p x) (p y) = gap (p u) (p v)
      unfold gap
      omega
  simpa [m] using (card_le_card sub).trans card_image_le

end H1LongRows
end

noncomputable section
namespace H2LongRows

open Finset OMAHalfTurnPrice

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have eq := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at eq
  simpa only [Fin.rev_rev] using eq.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have hi := i.isLt
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

/-- Each orientation uses at most ceil((n-g)/2) old protected lengths. -/
theorem old_lengths {n g : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm * p * Fin.revPerm = p) (B : Finset ℕ)
    (unique : ∀ b ∈ B, ∀ i j : Fin n, i < j →
      gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 →
      (gap i j = g ∧ gap (p i) (p j) = b) ∨
      (gap i j = b ∧ gap (p i) (p j) = g)) :
    (B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p)).card ≤ 2*((n-g+1)/2) := by
  let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g))).image (H1LongRows.colLeg f g)
  have reverse (i : Fin n) : p.symm i.rev = (p.symm i).rev := by
    apply p.injective
    rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]
  have rowbound := H1LongRows.halfturn_row_capacity (g := g) p (turns p (commutes turn))
  have colbound := H1LongRows.halfturn_row_capacity (g := g) p.symm (turns p.symm reverse)
  have sub : B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p) ⊆ rows p ∪ rows p.symm := by
    intro b hb
    obtain ⟨inB,old⟩ := mem_filter.mp hb
    obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp old
    rw [label_eq] at eq
    have e : gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 := by exact_mod_cast eq
    rcases unique b inB i j (mem_filter.mp he).2 e with ⟨x,y⟩ | ⟨x,y⟩
    · apply mem_union_left
      rw [← y]
      exact H1LongRows.in_row_image p i j x
    · apply mem_union_right
      rw [← x]
      have found := H1LongRows.in_row_image p.symm (p i) (p j) y
      change H1Exceptional.gap i j ∈ (univ : Finset (Fin (n-g))).image
        (H1LongRows.colLeg p.symm g)
      simpa only [Equiv.symm_apply_apply] using found
  have le := (card_le_card sub).trans (card_union_le _ _)
  change (rows p).card ≤ _ at rowbound
  change (rows p.symm).card ≤ _ at colbound
  omega

/-- Distinct large legs in one trial give distinct certified fresh colors.
The bound across anchors therefore sums into the exact OMA sum over swaps. -/
theorem sum_gains {G J C : Type*} [DecidableEq G] [DecidableEq J] [DecidableEq C]
    (gaps : Finset G) (trials : Finset J) (good : G → Finset J)
    (fresh : J → Finset C) (color : J → G → C)
    (allowed : ∀ g ∈ gaps, good g ⊆ trials)
    (seen : ∀ g ∈ gaps, ∀ j ∈ good g, color j g ∈ fresh j)
    (distinct : ∀ j ∈ trials, ∀ g ∈ gaps, ∀ k ∈ gaps,
      j ∈ good g → j ∈ good k → color j g = color j k → g = k) :
    (∑ g ∈ gaps, (good g).card) ≤ ∑ j ∈ trials, (fresh j).card := by
  classical
  have each (g : G) (hg : g ∈ gaps) :
      (good g).card = ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have eq : trials.filter (fun j => j ∈ good g) = good g := by
      ext j
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hj => allowed g hg hj
    simp [eq]
  calc
    _ = ∑ g ∈ gaps, ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := sum_congr rfl each
    _ = ∑ j ∈ trials, ∑ g ∈ gaps, (if j ∈ good g then 1 else 0 : ℕ) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      apply card_le_card_of_injOn (color j)
      · intro g hg
        exact seen g (mem_filter.mp hg).1 j (mem_filter.mp hg).2
      · intro g hg k hk eq
        exact distinct j hj g (mem_filter.mp hg).1 k (mem_filter.mp hk).1
          (mem_filter.mp hg).2 (mem_filter.mp hk).2 eq


def legal {n : ℕ} (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

theorem legal_of_exclusions {n : ℕ} {x y : Fin n}
    (hx : x.rev ≠ x) (hy : y.rev ≠ y) (xy : x ≠ y) (apart : y ≠ x.rev) :
    legal x y := by
  refine ⟨xy,?_⟩
  rintro i (rfl | rfl)
  · exact fun h => h.elim hx (Ne.symm apart)
  · rintro (eq | eq)
    · apply apart
      simpa only [Fin.rev_rev] using congrArg Fin.rev eq
    · exact hy eq

def view {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n) : ℤ :=
  ((x : ℤ)-i)^2 + ((p y : ℤ)-p i)^2

/-- The visible value from the rook moved into row x to an unchanged anchor i
really belongs to the OMA color set of the exchanged board. -/
theorem visible {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n)
    (ix : i ≠ x) (iy : i ≠ y) : view p x y i ∈ colors (p * Equiv.swap x y) := by
  let q := p * Equiv.swap x y
  have hit : label q (x,i) = view p x y i := by
    simp [label,view,q,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ix iy]
  rcases lt_or_gt_of_ne ix with lt | gt
  · refine mem_image.mpr ⟨(i,x), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
    have swap : label q (i,x) = label q (x,i) := by simp only [label]; ring
    exact swap.trans hit
  · exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨mem_univ _,gt⟩, hit⟩

/-- Interface for long-row interval certificates. Each incidence consists of
one surviving anchor and an absent squared length. Distinctness is needed
only among the anchors counted for the same trial. The conclusion is the
average-gain hypothesis in the submitted second half-turn reduction. -/
theorem interval_trials {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (anchors trials : Finset (Fin n)) (good : Fin n → Finset (Fin n))
    (allowed : ∀ i ∈ anchors, good i ⊆ trials)
    (ok : ∀ y ∈ trials, legal x y)
    (survive : ∀ i ∈ anchors, ∀ y ∈ good i, i ≠ x ∧ i ≠ y ∧ view p x y i ∉ colors p)
    (separate : ∀ y ∈ trials, ∀ i ∈ anchors, ∀ j ∈ anchors,
      y ∈ good i → y ∈ good j → view p x y i = view p x y j → i = j)
    (surplus : 3*trials.card < ∑ i ∈ anchors, (good i).card) :
    ∃ z : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal z y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap z y) \ colors p).card := by
  refine ⟨x,trials,ok,surplus.trans_le ?_⟩
  apply sum_gains anchors trials good _ (fun y i => view p x y i) allowed _ separate
  intro i hi y hy
  obtain ⟨ix,iy,absent⟩ := survive i hi y hy
  exact mem_sdiff.mpr ⟨visible p x y i ix iy, absent⟩

end H2LongRows
end

noncomputable section
namespace H2PrimeLegs

private theorem split_prime {p : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (h : (p : ℤ) ∣ u*v) : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  simpa only [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] using h

private theorem squares_zero {x y : ℤ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have hx : x^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  have hy : y^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  simpa using And.intro hx hy

private theorem positive_reps {a b c d m : ℤ}
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=m) (C : c^2+d^2=m)
    (divisor : m ∣ a*d-b*c ∨ m ∣ a*d+b*c) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ad := mul_pos ha hd
  have bc := mul_pos hb hc
  have dot_le : a*d+b*c ≤ m := by nlinarith only [A,C,sq_nonneg (a-d),sq_nonneg (b-c)]
  have hm : 0< m := by omega
  rcases divisor with hu | hv
  · have zero := Int.eq_zero_of_abs_lt_dvd hu (abs_lt.mpr (by constructor <;> omega))
    have det : (a*c+b*d)^2 + (a*d-b*c)^2 = m*m := by
      calc _ = (a^2+b^2)*(c^2+d^2) := by ring
           _ = _ := by rw [A,C]
    rw [zero] at det
    have prod : (a*c+b*d-m)*(a*c+b*d+m)=0 := by nlinarith only [det]
    have dot : a*c+b*d=m := by
      rcases mul_eq_zero.mp prod with h | h
      · omega
      · have := mul_pos ha hc
        have := mul_pos hb hd
        omega
    have z := squares_zero (x := a-c) (y := b-d) (by nlinarith only [A,C,dot])
    exact Or.inl (by omega)
  · have dot : a*d+b*c=m := by
      by_contra ne
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (lt_of_le_of_ne dot_le ne) hv
      omega
    have z := squares_zero (x := a-d) (y := b-c) (by nlinarith only [A,C,dot])
    exact Or.inr (by omega)

private theorem product_identity {a b c d m : ℤ} (A : a^2+b^2=m) (C : c^2+d^2=m) :
    (a*d-b*c)*(a*d+b*c)=m*(d^2-b^2) := by
  calc _ = (a^2+b^2)*d^2 - b^2*(c^2+d^2) := by ring
       _ = _ := by rw [A,C]; ring

/-- A prime norm has at most one unordered pair of positive legs. -/
theorem prime {a b c d p : ℕ} (hp : Nat.Prime p)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=p) (C : c^2+d^2=p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast C
  have split := split_prime hp ⟨_,product_identity A' C'⟩
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C' split
  exact_mod_cast eq

private theorem even_factors {a b c d m : ℤ} (A : a^2+b^2=2*m) (C : c^2+d^2=2*m) :
    (a*d-b*c)%2=0 ∧ (a*d+b*c)%2=0 := by
  have square (x : ℤ) : x^2%2 = x%2 := by
    rw [pow_two,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]
  have eqA : (a%2+b%2)%2=0 := by
    rw [← square a,← square b,← Int.add_emod,A]; omega
  have eqC : (c%2+d%2)%2=0 := by
    rw [← square c,← square d,← Int.add_emod,C]; omega
  rw [Int.sub_emod, Int.add_emod (a*d), Int.mul_emod a, Int.mul_emod b]
  have bb : b%2 = a%2 := by omega
  have dd : d%2 = c%2 := by omega
  rw [bb, dd]
  rcases Int.emod_two_eq_zero_or_one a with aa | aa <;>
    rcases Int.emod_two_eq_zero_or_one c with cc | cc <;> simp [aa,cc]

private theorem double_divides {p : ℕ} (odd : p%2=1) {x : ℤ}
    (hx : x%2=0) (div : (p:ℤ) ∣ x) : 2*(p:ℤ) ∣ x := by
  obtain ⟨k,rfl⟩ := div
  have odd' : (p:ℤ)%2=1 := by exact_mod_cast odd
  rw [Int.mul_emod,odd',one_mul,Int.emod_emod] at hx
  obtain ⟨l,hl⟩ := Int.dvd_of_emod_eq_zero hx
  exact ⟨l,by rw [hl]; ring⟩

/-- The odd prime factor in a twice-prime norm also forces uniqueness.
The determinant and the companion sum are even, so divisibility by p
lifts to divisibility by the complete norm. -/
theorem twice_prime {a b c d p : ℕ} (hp : Nat.Prime p) (odd : p%2=1)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=2*p) (C : c^2+d^2=2*p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=2*p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=2*p := by exact_mod_cast C
  have prod := product_identity A' C'
  have split := split_prime hp (u := (a:ℤ)*d-b*c) (v := (a:ℤ)*d+b*c)
    ⟨2*((d:ℤ)^2-b^2),by rw [prod]; ring⟩
  have even := even_factors A' C'
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C'
    (split.imp (double_divides odd even.1) (double_divides odd even.2))
  exact_mod_cast eq


private theorem mod_four_cases (z : ℕ) : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega

/-- Certificate obligation for a surviving entry of the odd-divisor sieve.
Excluding odd prime factors up to sqrt(2*g^2) suffices; no primality test
on the norm itself is assumed. -/
theorem sieve {g b a c : ℕ} (oddleg : g%2=1 ∨ b%2=1) (bp : 0< b) (bg : b< g)
    (survives : ∀ q : ℕ, Nat.Prime q → q≠2 → q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (ap : 0< a) (cp : 0< c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  let m := g^2+b^2
  have gp : 0< g := by omega
  have gm : 2 ≤ g := by omega
  have big : 4< m := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self gm, Nat.mul_self_le_mul_self bp]
  have lim : m ≤ 2*g^2 := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self bg.le]
  have primeCore (u : ℕ) (hu : 1< u) (odd : u%2=1) (dv : u∣m) (ub : u≤ m) :
      Nat.Prime u := by
    by_contra composite
    have qp := Nat.minFac_prime (by omega : u≠1)
    have qd := Nat.minFac_dvd u
    have ne : u.minFac ≠ 2 := by
      intro two
      rw [two] at qd
      have := Nat.mod_eq_zero_of_dvd qd
      omega
    exact survives u.minFac qp ne ((Nat.minFac_sq_le_self (by omega) composite).trans
      (ub.trans lim)) (dvd_trans qd dv)
  by_cases even : m%2=0
  · have residues (x : ℕ) : x^2%4=0 ∧ x%2=0 ∨ x^2%4=1 ∧ x%2=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases x with h | h | h | h <;> simp [h] <;> omega
    have g4 := residues g
    have b4 := residues b
    have m4 : m%4=2 := by
      have e : m%4=(g^2%4+b^2%4)%4 := Nat.add_mod _ _ _
      omega
    have half : m=2*(m/2) := by omega
    have odd : (m/2)%2=1 := by omega
    have hp := primeCore (m/2) (by omega) odd ⟨2,by omega⟩ (by omega)
    exact twice_prime hp odd ap cp gp bp (eq.trans half) half
  · have hp := primeCore m (by omega) (by omega) (dvd_refl _) (le_refl _)
    exact prime hp ap cp gp bp eq rfl

/-- Descend any common factor of two, since every representation of a multiple
of four must have both coordinates even. The odd-prime test is inherited. -/
theorem unique {g b a c : ℕ} (bp : 0 < b) (bg : b < g)
    (alive : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
    (ap : 0 < a) (cp : 0 < c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  induction g using Nat.strong_induction_on generalizing b a c with
  | h g ih =>
    by_cases h : g%2=1 ∨ b%2=1
    · exact sieve h bp bg alive ap cp eq
    let G := g/2
    let B := b/2
    have eg : g = 2*G := by unfold G; omega
    have eb : b = 2*B := by unfold B; omega
    have p4 : (a^2+c^2)%4=0 := by
      rw [eq,eg,eb]
      exact Nat.mod_eq_zero_of_dvd ⟨G^2+B^2,by ring⟩
    rw [Nat.add_mod,pow_two,pow_two,Nat.mul_mod,Nat.mul_mod c] at p4
    have ac : a=2*(a/2) ∧ c=2*(c/2) := by
      rcases mod_four_cases a with ha|ha|ha|ha <;>
        rcases mod_four_cases c with hc|hc|hc|hc <;> simp [ha,hc] at p4 <;> omega
    have newEq : (a/2)^2+(c/2)^2=G^2+B^2 := by
      rw [ac.1,ac.2,eg,eb] at eq
      nlinarith only [eq]
    have newLive : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q^2 ≤ 2*G^2 → ¬ q ∣ G^2+B^2 := by
      intro q qp qo qsq hd
      apply alive q qp qo (qsq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      rw [eg,eb,show (2*G)^2+(2*B)^2=4*(G^2+B^2) by ring]
      exact dvd_mul_of_dvd_right hd _
    have := ih G (by omega) (b:=B) (by omega) (by omega) newLive (by omega) (by omega) newEq
    omega


end H2PrimeLegs
end

noncomputable section
namespace H2IntervalCertificate

open Finset OMAHalfTurnPrice H2LongRows

def cols {n : ℕ} (c : Fin n) (B : Finset ℕ) :=
  univ.filter (fun j : Fin n => gap j c ∈ B)

def leftCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => b ≤ c.val)).card
def rightCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => c.val+b < n)).card

private theorem after_removing (B O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (B.filter P).card-O.card ≤ ((B\O).filter P).card := by
  have eq : (B\O).filter P = B.filter P \ O := by ext b; simp [and_assoc,and_comm]
  rw [eq]
  have a := card_sdiff_add_card_inter (B.filter P) O
  have b : ((B.filter P) ∩ O).card ≤ O.card := card_le_card inter_subset_right
  omega

theorem count_columns {n : ℕ} (c : Fin n) (B : Finset ℕ) (pos : ∀ b ∈ B, 0 < b) :
    leftCount c B + rightCount c B ≤ (cols c B).card := by
  let L := (cols c B).filter (fun j => j < c)
  let R := (cols c B).filter (fun j => c < j)
  have left : leftCount c B ≤ L.card := by
    let f (b : ℕ) : Fin n := ⟨c.val-b, by have := c.isLt; omega⟩
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by unfold gap f; simp only; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show (f b).val < c.val by dsimp [f]; omega)⟩
    · intro a ha b hb e
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      have eq := congrArg Fin.val e
      dsimp [f] at eq
      omega
  have right : rightCount c B ≤ R.card := by
    let f (b : ℕ) : Fin n := if h : c.val+b< n then ⟨c.val+b,h⟩ else c
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by simp only [f,dif_pos bc,gap]; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show c.val < (f b).val by simp only [f,dif_pos bc]; omega)⟩
    · intro a ha b hb e
      have eq := congrArg Fin.val e
      simp only [f,dif_pos (mem_filter.mp ha).2,dif_pos (mem_filter.mp hb).2] at eq
      omega
  have dis : Disjoint L R := by
    rw [disjoint_left]
    intro j l r
    exact (mem_filter.mp l).2.not_gt (mem_filter.mp r).2
  have sub : L ∪ R ⊆ cols c B := union_subset (filter_subset _ _) (filter_subset _ _)
  have u := card_le_card sub
  rw [card_union_of_disjoint dis] at u
  omega

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

abbrev Protected {n : ℕ} (g : Fin n) (B : Finset ℕ) :=
  ∀ b ∈ B, ∀ a c : ℕ, 0 < a → a < n → 0 < c → c < n →
    a^2+c^2 = g.val^2+b^2 → (a=g.val ∧ c=b) ∨ (a=b ∧ c=g.val)

/-- Every input apart from the quantified board is finite arithmetic independent
of the permutation. Hence one certificate at a size applies to all half-turn
placements of that size. -/
theorem certified {n : ℕ} [NeZero n] (hn : 3 < n)
    (G : Finset (Fin n)) (B : Fin n → Finset ℕ) (floor : Fin n → ℕ)
    (short : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g.val)
    (unique : ∀ g ∈ G, Protected g (B g))
    (lower : ∀ g ∈ G, ∀ c : Fin n, floor g ≤
      ((leftCount c (B g) - 2*((n-g.val+1)/2)) + (rightCount c (B g) - 2*((n-g.val+1)/2))) - 3)
    (surplus : 3*n < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let middle : Fin n := ⟨(n-1)/2,by omega⟩
  let bad : Finset (Fin n) := {0,(0 : Fin n).rev,middle}
  let trials := (univ : Finset (Fin n)) \ bad
  let old (g : Fin n) := (B g).filter (fun b => ((g.val^2+b^2 : ℕ) : ℤ) ∈ colors p)
  let F (g : Fin n) := B g \ old g
  let good (g : Fin n) := ((cols (p g) (F g)).image p.symm) \ bad
  have boundGap (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ev : a.val ≠ b.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) (hg : g ∈ G) : (old g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := boundGap i j ij.ne
    have v := boundGap (p i) (p j) (p.injective.ne ij.ne)
    exact unique g hg b hb _ _ u.1 u.2 v.1 v.2 e
  have legalTrials (y : Fin n) (hy : y ∈ trials) : legal 0 y := by
    have h := (mem_sdiff.mp hy).2
    simp only [bad,mem_insert,mem_singleton,not_or] at h
    apply legal_of_exclusions _ _ (Ne.symm h.1) h.2.1
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev,Fin.val_zero] at e; omega
    · intro eq
      apply h.2.2
      apply Fin.ext
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev] at e
      have := y.isLt
      dsimp [middle]; omega
  have facts (g y : Fin n) (hy : y ∈ good g) :
      gap (p y) (p g) ∈ F g := by
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
    subst y
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
  have counts (g : Fin n) (hg : g ∈ G) : floor g ≤ (good g).card := by
    have L := after_removing (B g) (old g) (fun b => b ≤ (p g).val)
    have R := after_removing (B g) (old g) (fun b => (p g).val+b < n)
    change leftCount (p g) (B g) - (old g).card ≤ leftCount (p g) (F g) at L
    change rightCount (p g) (B g) - (old g).card ≤ rightCount (p g) (F g) at R
    have C := count_columns (p g) (F g) (fun b hb => (short g hg b (mem_sdiff.mp hb).1).1)
    have imageSize := card_image_of_injective (cols (p g) (F g)) p.symm.injective
    have d := card_sdiff_add_card_inter ((cols (p g) (F g)).image p.symm) bad
    have inter : (((cols (p g) (F g)).image p.symm) ∩ bad).card ≤ bad.card :=
      card_le_card inter_subset_right
    have bsize : bad.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    have f := lower g hg (p g)
    have o := cap g hg
    change floor g ≤ (((cols (p g) (F g)).image p.symm) \ bad).card
    omega
  apply interval_trials p 0 G trials good
  · intro g _ y hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  · exact legalTrials
  · intro g hg y hy
    obtain ⟨hb,absent⟩ := mem_sdiff.mp (facts g y hy)
    have small := short g hg _ hb
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at small
    · intro eq; subst y; simp [gap] at small
    · rw [view_zero]
      exact fun present => absent (mem_filter.mpr ⟨hb,present⟩)
  · intro y _ g hg t ht gy ty e
    have gb := (mem_sdiff.mp (facts g y gy)).1
    have tb := (mem_sdiff.mp (facts t y ty)).1
    have gs := short g hg _ gb
    have ts := short t ht _ tb
    rw [view_zero,view_zero] at e
    have eq : t.val^2 + gap (p y) (p t)^2 = g.val^2 + gap (p y) (p g)^2 := by
      exact_mod_cast e.symm
    rcases unique g hg _ gb t.val _ (by omega) t.isLt ts.1 (by have := t.isLt; omega) eq with h | h
    · exact Fin.ext h.1.symm
    · omega
  · have tc : trials.card ≤ n := (card_le_card (subset_univ trials)).trans (by simp)
    exact (Nat.mul_le_mul_left 3 tc).trans_lt (surplus.trans_le (sum_le_sum counts))


/-- A single table works across an interval. Unique representations are
checked only in the box below Y. The two prefix counts use an X-column
subinterval containing the anchor, and the budget uses the upper endpoint. -/
theorem interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (unique : ∀ g ∈ G, ∀ b ∈ B g, ∀ a c : ℕ, 0 < a → a < Y → 0 < c → c < Y →
      a^2+c^2=g^2+b^2 → (a=g ∧ c=b) ∨ (a=b ∧ c=g))
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  let S := univ.filter (fun g : Fin n => g.val ∈ G)
  have total : (∑ g ∈ S, floor g.val) = ∑ g ∈ G, floor g := by
    apply sum_bij (fun g _ => g.val)
    · exact fun _ hg => (mem_filter.mp hg).2
    · exact fun _ _ _ _ eq => Fin.ext eq
    · intro b hb
      let g : Fin n := ⟨b,lt_of_lt_of_le (gsmall b hb) lo⟩
      exact ⟨g,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
    · intro _ _; rfl
  apply certified (lt_of_lt_of_le start lo) S (fun g => B g.val) (fun g => floor g.val)
      (fun g hg => legs g.val (mem_filter.mp hg).2) _ _ _ p turn
  · intro g hg b hb a c ap an cp cn eq
    exact unique g.val (mem_filter.mp hg).2 b hb a c ap (an.trans_le hi) cp (cn.trans_le hi) eq
  · intro g hg c
    let k := min c.val (X-1)
    have hx : k < X := by dsimp [k]; omega
    have L : ((B g.val).filter (fun b => b ≤ k)).card ≤ leftCount c (B g.val) := by
      apply card_le_card
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.trans (min_le_left _ _)⟩
    have R : ((B g.val).filter (fun b => b ≤ X-1-k)).card ≤ rightCount c (B g.val) := by
      apply card_le_card
      intro b hb
      obtain ⟨inB,bt⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨inB,?_⟩
      have := c.isLt
      dsimp [k] at bt; omega
    have floorBound := lower g.val (mem_filter.mp hg).2 k hx
    omega
  · rw [total]
    exact (Nat.mul_le_mul_left 3 hi).trans_lt surplus


/-- Odd-divisor sieving certifies the uniqueness premise independently of the
upper coordinate bound. The remaining interval inputs are integer counts. -/
theorem sieved_interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (sieved : ∀ g ∈ G, ∀ b ∈ B g, ∀ q : ℕ, Nat.Prime q → q≠2 →
      q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply interval start lo hi G B floor gsmall legs _ lower surplus p turn
  intro g hg b hb a c ap _ cp _ eq
  obtain ⟨bp,bg⟩ := legs g hg b hb
  exact H2PrimeLegs.unique bp bg (sieved g hg b hb) ap cp eq
end H2IntervalCertificate
end
noncomputable section
namespace H2RadixCount
open Finset

/-- Place the exponents in S in separate radix lanes of s bits. -/
def pack (s : ℕ) (S : Finset ℕ) := ∑ d ∈ S, 2^(s*d)

/-- Since every radix power equals one modulo radix minus one, a bounded
finite cardinality is recovered by a single remainder. -/
theorem pack_mod (s : ℕ) (S : Finset ℕ) (base : 1<2^s) (few : S.card<2^s-1) :
    pack s S % (2^s-1)=S.card := by
  let q := 2^s-1
  have unit : Nat.ModEq q (2^s) 1 := by
    change 2^s%q=1%q
    have eq : 2^s=q+1 := by dsimp [q]; omega
    conv_lhs => rw [eq]
    simp
  have modulus (T : Finset ℕ) : Nat.ModEq q (pack s T) T.card := by
    induction T using Finset.induction_on with
    | empty => simp [pack,Nat.ModEq]
    | @insert a T ha ih =>
      rw [pack,sum_insert ha,card_insert_of_notMem ha,pow_mul, Nat.add_comm T.card]
      have one : Nat.ModEq q ((2^s)^a) 1 := by simpa using unit.pow a
      exact one.add ih
  have done : pack s S%q=S.card%q := modulus S
  exact done.trans (Nat.mod_eq_of_lt few)

private theorem pack_bounded (s : ℕ) (sp : 0< s) (k : ℕ) :
    ∀ (S : Finset ℕ), (∀ d∈S, d< k) →
    pack s S<2^(s*k) ∧
      ∀ i : ℕ, (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  induction k with
  | zero =>
    intro S h
    have E : S=∅ := eq_empty_iff_forall_notMem.mpr (fun d hd => by have := h d hd; omega)
    simp [E,pack]
  | succ k ih =>
    intro S h
    have grow : s*k+1≤ s*(k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have bound := Nat.pow_le_pow_right (by decide : 0<2) grow
    by_cases has : k∈S
    · let T := S.erase k
      have small : ∀ d∈T, d< k := by
        intro d hd
        obtain ⟨ne,old⟩ := mem_erase.mp hd
        have := h d old
        omega
      obtain ⟨below,bits⟩ := ih T small
      have eq : pack s S=pack s T+2^(s*k) := by
        have e : insert k T=S := insert_erase has
        conv_lhs => rw [← e,pack,sum_insert (notMem_erase _ _),Nat.add_comm]
        rfl
      refine ⟨?_,?_⟩
      · rw [eq]
        rw [pow_succ] at bound
        omega
      · intro i
        rw [eq,← Nat.or_two_pow_eq_add_of_lt below,Nat.testBit_or,Bool.or_eq_true,
          Nat.testBit_two_pow,bits,decide_eq_true_eq]
        constructor
        · rintro (⟨d,hd,e⟩|e)
          · exact ⟨d,(mem_erase.mp hd).2,e⟩
          · exact ⟨k,has,e⟩
        · rintro ⟨d,hd,e⟩
          by_cases same : d=k
          · exact Or.inr (same ▸ e)
          · exact Or.inl ⟨d,mem_erase.mpr ⟨same,hd⟩,e⟩
    · obtain ⟨lo,bits⟩ := ih S (fun d hd => by
        have := h d hd
        have ne : d≠k := by rintro rfl; exact has hd
        omega)
      exact ⟨lo.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega)),bits⟩

theorem pack_bits (s : ℕ) (sp : 0< s) (S : Finset ℕ) (i : ℕ) :
    (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  exact (pack_bounded s sp (S.sup id+1) S (fun d hd =>
    Nat.lt_succ_of_le (le_sup (f := id) hd))).2 i

/-- An arbitrary independently computed integer with exactly these
occupied bit positions has the same single-remainder cardinality. -/
theorem read_count {s m : ℕ} (sp : 0< s) (S : Finset ℕ)
    (support : ∀ i, m.testBit i=true ↔ ∃ d∈S, s*d=i) (few : S.card<2^s-1) :
    m%(2^s-1)=S.card := by
  have eq : m=pack s S := Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr
    ((support i).trans (pack_bits s sp S i).symm))
  exact eq ▸ pack_mod s S (by omega) few

end H2RadixCount
end

noncomputable section
namespace RookSweep
open Finset H2RadixCount

/-- The repeating low-bit mask, represented as a geometric series. -/
def pattern (L : ℕ) : ℕ := ((1 <<< (16*L))-1)/65535

private theorem pattern_eq (L : ℕ) : pattern L=pack 16 (range L) := by
  have mul (k : ℕ) : pack 16 (range k)*65535=2^(16*k)-1 := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      have step : pack 16 (range (k+1))=pack 16 (range k)+2^(16*k) := by
        simp [pack,sum_range_succ]
      rw [step,Nat.add_mul,ih,show 16*(k+1)=16*k+16 by omega,pow_add]
      have pos : 0<2^(16*k) := Nat.two_pow_pos _
      norm_num
      omega
  rw [pattern,Nat.one_shiftLeft,←mul L,Nat.mul_div_cancel _ (by decide)]

def classWord (A L r : ℕ) := (A >>> r) &&& pattern L

theorem class_count_fiber {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L)
    (few : (S.filter fun i => i%16=r).card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card := by
  let C := S.filter fun i => i%16=r
  let D := C.image (fun i => i/16)
  have card : D.card=C.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    have aa : a%16=r := (mem_filter.mp ha).2
    have bb : b%16=r := (mem_filter.mp hb).2
    change a/16=b/16 at eq
    omega
  change _=C.card
  rw [←card]
  have cap : D.card < 2^16-1 := by
    rw [card]
    exact few
  apply read_count (s := 16) (by decide) D _ cap
  intro i
  rw [classWord,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,pattern_eq,
    pack_bits 16 (by decide),bits]
  constructor
  · rintro ⟨hit,⟨j,hj,e⟩⟩
    refine ⟨(r+i)/16,mem_image.mpr ⟨r+i,mem_filter.mpr ⟨hit,by omega⟩,rfl⟩,by omega⟩
  · rintro ⟨j,hj,eq⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨ins,modulus⟩ := mem_filter.mp hd
    have small := bound d ins
    have e : r+i=d := by omega
    exact ⟨e ▸ ins,⟨d/16,mem_range.mpr (by omega),eq⟩⟩

theorem class_count {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L) (few : S.card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card :=
  class_count_fiber S r hr bits bound ((card_le_card (filter_subset _ _)).trans_lt few)

def prodOddTree (fuel lo hi : Nat) : Nat :=
  if lo > hi then 1
  else if lo == hi then 2 * lo + 1
  else match fuel with
    | 0 => 1
    | f + 1 =>
      let mid := (lo + hi) / 2
      prodOddTree f lo mid * prodOddTree f (mid + 1) hi

private theorem dvd_prodOddTree :
    ∀ fuel lo hi k : Nat, lo ≤ k → k ≤ hi → hi - lo < (2 : Nat) ^ fuel →
      (2 * k + 1) ∣ prodOddTree fuel lo hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi k hlo hhi hlt
    have heq : lo = hi := by omega
    subst heq
    have hk : k = lo := by omega
    subst hk
    unfold prodOddTree
    have hnotgt : ¬ (k > k) := by omega
    simp only [hnotgt, ↓reduceIte, beq_self_eq_true]; exact dvd_refl _
  | succ f ih =>
    intro lo hi k hlo hhi hlt
    unfold prodOddTree
    have hnotgt : ¬ (lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte]
    by_cases heq : lo = hi
    · subst heq
      have hk : k = lo := by omega
      subst hk
      simp only [beq_self_eq_true, ↓reduceIte]; exact dvd_refl _
    · have hneq : (lo == hi) = false := beq_false_of_ne heq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hpow : (2 : Nat) ^ (f + 1) = 2 * (2 : Nat) ^ f := by ring
      by_cases hk : k ≤ mid
      · have h1 : mid - lo < 2 ^ f := by omega
        exact dvd_mul_of_dvd_left (ih lo mid k hlo hk h1) _
      · have h2 : hi - (mid + 1) < 2 ^ f := by omega
        exact dvd_mul_of_dvd_right (ih (mid + 1) hi k (by omega) hhi h2) _

private theorem prime_dvd_oddProd {q : Nat} (hq : Nat.Prime q) (hne2 : q ≠ 2)
    (hle : q ≤ 90247) : q ∣ prodOddTree 16 1 45123 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact False.elim (hne2 rfl)
    · exact h
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  let k := (q - 1) / 2
  have hqeq : q = 2 * k + 1 := by omega
  rw [hqeq]
  exact dvd_prodOddTree 16 1 45123 k (by omega) (by omega) (by norm_num)



private def testPrime (q : ℕ) : Bool :=
  (2 ≤ q) && (q ≤ 90247) && (Nat.gcd q (Nat.factorial (min (q-1) 301)) == 1)

private theorem testPrime_sound {q : ℕ} (h : testPrime q = true) : q.Prime := by
  simp only [testPrime,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨lo,hi⟩,cop⟩ := h
  by_contra bad
  have lb := (Nat.minFac_prime (show q≠1 by omega)).two_le
  have sq := Nat.minFac_sq_le_self (show 0<q by omega) bad
  have small : q.minFac ≤ min (q-1) 301 := by
    rw [le_min_iff]
    have less : q.minFac < q := by nlinarith
    exact ⟨by omega, by nlinarith⟩
  have divides := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) small)
  rw [cop] at divides
  have := Nat.le_of_dvd (by decide : 0 < 1) divides
  omega

inductive Book where
  | leaf (q r : ℕ)
  | fork (a b : Book)
  | band (start : ℕ) (a : Book)

def Book.mass : Book → ℕ
  | .leaf q _ => q ^ (90247 / (q-1))
  | .fork a b => a.mass * b.mass
  | .band _ a => a.mass

def Book.low : Book → ℕ
  | .leaf q _ => q
  | .fork a b => min a.low b.low
  | .band start _ => start

def Book.audit : Book → Bool
  | .leaf q r => testPrime q && (if r == 0 then q % 4 == 3 else (r*r + 1) % q == 0)
  | .fork a b => a.audit && b.audit
  | .band start a => (start ≤ a.low) && a.audit

def stripe (q : ℕ) : ℕ :=
  ((1 <<< (q*(63813/q+1))) - 1) / ((1 <<< q) - 1)

def strike (g q r : ℕ) : ℕ :=
  if r == 0 then if g % q == 0 then stripe q else 0 else
    let x := r*g % q
    (stripe q <<< x) ||| (stripe q <<< (q - x))

def Book.block (g : ℕ) : Book → ℕ
  | .leaf q r => strike g q r
  | .fork a b => a.block g ||| b.block g
  | .band start a => if start^2 ≤ 2*g^2 then a.block g else 0

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
def table : Book := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.band 3 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3 0) (.leaf 5 2)) (.fork (.leaf 7 0) (.leaf 11 0))) (.fork (.fork (.leaf 13 5) (.leaf 17 4)) (.fork (.leaf 19 0) (.leaf 23 0)))) (.fork (.fork (.fork (.leaf 29 12) (.leaf 31 0)) (.fork (.leaf 37 6) (.leaf 41 9))) (.fork (.fork (.leaf 43 0) (.leaf 47 0)) (.fork (.leaf 53 23) (.leaf 59 0)))))
    (.fork (.fork (.fork (.fork (.leaf 61 11) (.leaf 67 0)) (.fork (.leaf 71 0) (.leaf 73 27))) (.fork (.fork (.leaf 79 0) (.leaf 83 0)) (.fork (.leaf 89 34) (.leaf 97 22)))) (.fork (.fork (.fork (.leaf 101 10) (.leaf 103 0)) (.fork (.leaf 107 0) (.leaf 109 33))) (.fork (.fork (.leaf 113 15) (.leaf 127 0)) (.fork (.leaf 131 0) (.leaf 137 37))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 139 0) (.leaf 149 44)) (.fork (.leaf 151 0) (.leaf 157 28))) (.fork (.fork (.leaf 163 0) (.leaf 167 0)) (.fork (.leaf 173 80) (.leaf 179 0)))) (.fork (.fork (.fork (.leaf 181 19) (.leaf 191 0)) (.fork (.leaf 193 81) (.leaf 197 14))) (.fork (.fork (.leaf 199 0) (.leaf 211 0)) (.fork (.leaf 223 0) (.leaf 227 0)))))
    (.fork (.fork (.fork (.fork (.leaf 229 107) (.leaf 233 89)) (.fork (.leaf 239 0) (.leaf 241 64))) (.fork (.fork (.leaf 251 0) (.leaf 257 16)) (.fork (.leaf 263 0) (.leaf 269 82)))) (.fork (.fork (.fork (.leaf 271 0) (.leaf 277 60)) (.fork (.leaf 281 53) (.leaf 283 0))) (.fork (.fork (.leaf 293 138) (.leaf 307 0)) (.fork (.leaf 311 0) (.leaf 313 25)))))))) (.band 317 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 317 114) (.leaf 331 0)) (.fork (.leaf 337 148) (.leaf 347 0))) (.fork (.fork (.leaf 349 136) (.leaf 353 42)) (.fork (.leaf 359 0) (.leaf 367 0)))) (.fork (.fork (.fork (.leaf 373 104) (.leaf 379 0)) (.fork (.leaf 383 0) (.leaf 389 115))) (.fork (.fork (.leaf 397 63) (.leaf 401 20)) (.fork (.leaf 409 143) (.leaf 419 0)))))
    (.fork (.fork (.fork (.fork (.leaf 421 29) (.leaf 431 0)) (.fork (.leaf 433 179) (.leaf 439 0))) (.fork (.fork (.leaf 443 0) (.leaf 449 67)) (.fork (.leaf 457 109) (.leaf 461 48)))) (.fork (.fork (.fork (.leaf 463 0) (.leaf 467 0)) (.fork (.leaf 479 0) (.leaf 487 0))) (.fork (.fork (.leaf 491 0) (.leaf 499 0)) (.fork (.leaf 503 0) (.leaf 509 208))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 521 235) (.leaf 523 0)) (.fork (.leaf 541 52) (.leaf 547 0))) (.fork (.fork (.leaf 557 118) (.leaf 563 0)) (.fork (.leaf 569 86) (.leaf 571 0)))) (.fork (.fork (.fork (.leaf 577 24) (.leaf 587 0)) (.fork (.leaf 593 77) (.leaf 599 0))) (.fork (.fork (.leaf 601 125) (.leaf 607 0)) (.fork (.leaf 613 35) (.leaf 617 194)))))
    (.fork (.fork (.fork (.fork (.leaf 619 0) (.leaf 631 0)) (.fork (.leaf 641 154) (.leaf 643 0))) (.fork (.fork (.leaf 647 0) (.leaf 653 149)) (.fork (.leaf 659 0) (.leaf 661 106)))) (.fork (.fork (.fork (.leaf 673 58) (.leaf 677 26)) (.fork (.leaf 683 0) (.leaf 691 0))) (.fork (.fork (.leaf 701 135) (.leaf 709 96)) (.fork (.leaf 719 0) (.leaf 727 0))))))))) (.fork (.band 733 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 733 353) (.leaf 739 0)) (.fork (.leaf 743 0) (.leaf 751 0))) (.fork (.fork (.leaf 757 87) (.leaf 761 39)) (.fork (.leaf 769 62) (.leaf 773 317)))) (.fork (.fork (.fork (.leaf 787 0) (.leaf 797 215)) (.fork (.leaf 809 318) (.leaf 811 0))) (.fork (.fork (.leaf 821 295) (.leaf 823 0)) (.fork (.leaf 827 0) (.leaf 829 246)))))
    (.fork (.fork (.fork (.fork (.leaf 839 0) (.leaf 853 333)) (.fork (.leaf 857 207) (.leaf 859 0))) (.fork (.fork (.leaf 863 0) (.leaf 877 151)) (.fork (.leaf 881 387) (.leaf 883 0)))) (.fork (.fork (.fork (.leaf 887 0) (.leaf 907 0)) (.fork (.leaf 911 0) (.leaf 919 0))) (.fork (.fork (.leaf 929 324) (.leaf 937 196)) (.fork (.leaf 941 97) (.leaf 947 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 953 442) (.leaf 967 0)) (.fork (.leaf 971 0) (.leaf 977 252))) (.fork (.fork (.leaf 983 0) (.leaf 991 0)) (.fork (.leaf 997 161) (.leaf 1009 469)))) (.fork (.fork (.fork (.leaf 1013 45) (.leaf 1019 0)) (.fork (.leaf 1021 374) (.leaf 1031 0))) (.fork (.fork (.leaf 1033 355) (.leaf 1039 0)) (.fork (.leaf 1049 426) (.leaf 1051 0)))))
    (.fork (.fork (.fork (.fork (.leaf 1061 103) (.leaf 1063 0)) (.fork (.leaf 1069 249) (.leaf 1087 0))) (.fork (.fork (.leaf 1091 0) (.leaf 1093 530)) (.fork (.leaf 1097 341) (.leaf 1103 0)))) (.fork (.fork (.fork (.leaf 1109 354) (.leaf 1117 214)) (.fork (.leaf 1123 0) (.leaf 1129 168))) (.fork (.fork (.leaf 1151 0) (.leaf 1153 140)) (.fork (.leaf 1163 0) (.leaf 1171 0)))))))) (.band 1181 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1181 243) (.leaf 1187 0)) (.fork (.leaf 1193 186) (.leaf 1201 49))) (.fork (.fork (.leaf 1213 495) (.leaf 1217 78)) (.fork (.leaf 1223 0) (.leaf 1229 597)))) (.fork (.fork (.fork (.leaf 1231 0) (.leaf 1237 546)) (.fork (.leaf 1249 585) (.leaf 1259 0))) (.fork (.fork (.leaf 1277 113) (.leaf 1279 0)) (.fork (.leaf 1283 0) (.leaf 1289 479)))))
    (.fork (.fork (.fork (.fork (.leaf 1291 0) (.leaf 1297 36)) (.fork (.leaf 1301 51) (.leaf 1303 0))) (.fork (.fork (.leaf 1307 0) (.leaf 1319 0)) (.fork (.leaf 1321 257) (.leaf 1327 0)))) (.fork (.fork (.fork (.leaf 1361 614) (.leaf 1367 0)) (.fork (.leaf 1373 668) (.leaf 1381 366))) (.fork (.fork (.leaf 1399 0) (.leaf 1409 452)) (.fork (.leaf 1423 0) (.leaf 1427 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 1429 620) (.leaf 1433 542)) (.fork (.leaf 1439 0) (.leaf 1447 0))) (.fork (.fork (.leaf 1451 0) (.leaf 1453 497)) (.fork (.leaf 1459 0) (.leaf 1471 0)))) (.fork (.fork (.fork (.leaf 1481 465) (.leaf 1483 0)) (.fork (.leaf 1487 0) (.leaf 1489 225))) (.fork (.fork (.leaf 1493 432) (.leaf 1499 0)) (.fork (.leaf 1511 0) (.leaf 1523 0)))))
    (.fork (.fork (.fork (.fork (.leaf 1531 0) (.leaf 1543 0)) (.fork (.leaf 1549 88) (.leaf 1553 339))) (.fork (.fork (.leaf 1559 0) (.leaf 1567 0)) (.fork (.leaf 1571 0) (.leaf 1579 0)))) (.fork (.fork (.fork (.leaf 1583 0) (.leaf 1597 610)) (.fork (.leaf 1601 40) (.leaf 1607 0))) (.fork (.fork (.leaf 1609 523) (.leaf 1613 127)) (.fork (.leaf 1619 0) (.leaf 1621 166)))))))))) (.fork (.fork (.band 1627 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1627 0) (.leaf 1637 316)) (.fork (.leaf 1657 783) (.leaf 1663 0))) (.fork (.fork (.leaf 1667 0) (.leaf 1669 220)) (.fork (.leaf 1693 92) (.leaf 1697 414)))) (.fork (.fork (.fork (.leaf 1699 0) (.leaf 1709 390)) (.fork (.leaf 1721 473) (.leaf 1723 0))) (.fork (.fork (.leaf 1733 410) (.leaf 1741 59)) (.fork (.leaf 1747 0) (.leaf 1753 713)))))
    (.fork (.fork (.fork (.fork (.leaf 1759 0) (.leaf 1777 775)) (.fork (.leaf 1783 0) (.leaf 1787 0))) (.fork (.fork (.leaf 1789 724) (.leaf 1801 824)) (.fork (.leaf 1811 0) (.leaf 1823 0)))) (.fork (.fork (.fork (.leaf 1831 0) (.leaf 1847 0)) (.fork (.leaf 1861 61) (.leaf 1867 0))) (.fork (.fork (.leaf 1871 0) (.leaf 1873 737)) (.fork (.leaf 1877 137) (.leaf 1879 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 1889 331) (.leaf 1901 218)) (.fork (.leaf 1907 0) (.leaf 1913 712))) (.fork (.fork (.leaf 1931 0) (.leaf 1933 598)) (.fork (.leaf 1949 589) (.leaf 1951 0)))) (.fork (.fork (.fork (.leaf 1973 259) (.leaf 1979 0)) (.fork (.leaf 1987 0) (.leaf 1993 834))) (.fork (.fork (.leaf 1997 412) (.leaf 1999 0)) (.fork (.leaf 2003 0) (.leaf 2011 0)))))
    (.fork (.fork (.fork (.fork (.leaf 2017 229) (.leaf 2027 0)) (.fork (.leaf 2029 992) (.leaf 2039 0))) (.fork (.fork (.leaf 2053 244) (.leaf 2063 0)) (.fork (.leaf 2069 164) (.leaf 2081 102)))) (.fork (.fork (.fork (.leaf 2083 0) (.leaf 2087 0)) (.fork (.leaf 2089 789) (.leaf 2099 0))) (.fork (.fork (.leaf 2111 0) (.leaf 2113 65)) (.fork (.leaf 2129 372) (.leaf 2131 0)))))))) (.band 2137 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2137 296) (.leaf 2141 419)) (.fork (.leaf 2143 0) (.leaf 2153 232))) (.fork (.fork (.leaf 2161 147) (.leaf 2179 0)) (.fork (.leaf 2203 0) (.leaf 2207 0)))) (.fork (.fork (.fork (.leaf 2213 1083) (.leaf 2221 790)) (.fork (.leaf 2237 1021) (.leaf 2239 0))) (.fork (.fork (.leaf 2243 0) (.leaf 2251 0)) (.fork (.leaf 2267 0) (.leaf 2269 982)))))
    (.fork (.fork (.fork (.fork (.leaf 2273 290) (.leaf 2281 710)) (.fork (.leaf 2287 0) (.leaf 2293 600))) (.fork (.fork (.leaf 2297 365) (.leaf 2309 688)) (.fork (.leaf 2311 0) (.leaf 2333 108)))) (.fork (.fork (.fork (.leaf 2339 0) (.leaf 2341 153)) (.fork (.leaf 2347 0) (.leaf 2351 0))) (.fork (.fork (.leaf 2357 633) (.leaf 2371 0)) (.fork (.leaf 2377 1134) (.leaf 2381 69))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 2383 0) (.leaf 2389 285)) (.fork (.leaf 2393 971) (.leaf 2399 0))) (.fork (.fork (.leaf 2411 0) (.leaf 2417 592)) (.fork (.leaf 2423 0) (.leaf 2437 398)))) (.fork (.fork (.fork (.leaf 2441 672) (.leaf 2447 0)) (.fork (.leaf 2459 0) (.leaf 2467 0))) (.fork (.fork (.leaf 2473 567) (.leaf 2477 915)) (.fork (.leaf 2503 0) (.leaf 2521 71)))))
    (.fork (.fork (.fork (.fork (.leaf 2531 0) (.leaf 2539 0)) (.fork (.leaf 2543 0) (.leaf 2549 357))) (.fork (.fork (.leaf 2551 0) (.leaf 2557 611)) (.fork (.leaf 2579 0) (.leaf 2591 0)))) (.fork (.fork (.fork (.leaf 2593 918) (.leaf 2609 389)) (.fork (.leaf 2617 667) (.leaf 2621 472))) (.fork (.fork (.leaf 2633 1224) (.leaf 2647 0)) (.fork (.leaf 2657 163) (.leaf 2659 0))))))))) (.fork (.band 2663 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2663 0) (.leaf 2671 0)) (.fork (.leaf 2677 550) (.leaf 2683 0))) (.fork (.fork (.leaf 2687 0) (.leaf 2689 1142)) (.fork (.leaf 2693 859) (.leaf 2699 0)))) (.fork (.fork (.fork (.leaf 2707 0) (.leaf 2711 0)) (.fork (.leaf 2713 887) (.leaf 2719 0))) (.fork (.fork (.leaf 2729 1102) (.leaf 2731 0)) (.fork (.leaf 2741 656) (.leaf 2749 640)))))
    (.fork (.fork (.fork (.fork (.leaf 2753 794) (.leaf 2767 0)) (.fork (.leaf 2777 190) (.leaf 2789 167))) (.fork (.fork (.leaf 2791 0) (.leaf 2797 603)) (.fork (.leaf 2801 1258) (.leaf 2803 0)))) (.fork (.fork (.fork (.leaf 2819 0) (.leaf 2833 1357)) (.fork (.leaf 2837 416) (.leaf 2843 0))) (.fork (.fork (.leaf 2851 0) (.leaf 2857 896)) (.fork (.leaf 2861 1202) (.leaf 2879 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 2887 0) (.leaf 2897 1120)) (.fork (.leaf 2903 0) (.leaf 2909 878))) (.fork (.fork (.leaf 2917 54) (.leaf 2927 0)) (.fork (.leaf 2939 0) (.leaf 2953 1226)))) (.fork (.fork (.fork (.leaf 2957 1222) (.leaf 2963 0)) (.fork (.leaf 2969 964) (.leaf 2971 0))) (.fork (.fork (.leaf 2999 0) (.leaf 3001 1353)) (.fork (.leaf 3011 0) (.leaf 3019 0)))))
    (.fork (.fork (.fork (.fork (.leaf 3023 0) (.leaf 3037 281)) (.fork (.leaf 3041 774) (.leaf 3049 475))) (.fork (.fork (.leaf 3061 501) (.leaf 3067 0)) (.fork (.leaf 3079 0) (.leaf 3083 0)))) (.fork (.fork (.fork (.leaf 3089 393) (.leaf 3109 727)) (.fork (.leaf 3119 0) (.leaf 3121 79))) (.fork (.fork (.leaf 3137 56) (.leaf 3163 0)) (.fork (.leaf 3167 0) (.leaf 3169 1325)))))))) (.band 3181 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3181 282) (.leaf 3187 0)) (.fork (.leaf 3191 0) (.leaf 3203 0))) (.fork (.fork (.leaf 3209 484) (.leaf 3217 1436)) (.fork (.leaf 3221 234) (.leaf 3229 839)))) (.fork (.fork (.fork (.leaf 3251 0) (.leaf 3253 1598)) (.fork (.leaf 3257 291) (.leaf 3259 0))) (.fork (.fork (.leaf 3271 0) (.leaf 3299 0)) (.fork (.leaf 3301 1212) (.leaf 3307 0)))))
    (.fork (.fork (.fork (.fork (.leaf 3313 407) (.leaf 3319 0)) (.fork (.leaf 3323 0) (.leaf 3329 1600))) (.fork (.fork (.leaf 3331 0) (.leaf 3343 0)) (.fork (.leaf 3347 0) (.leaf 3359 0)))) (.fork (.fork (.fork (.leaf 3361 900) (.leaf 3371 0)) (.fork (.leaf 3373 1105) (.leaf 3389 1344))) (.fork (.fork (.leaf 3391 0) (.leaf 3407 0)) (.fork (.leaf 3413 1471) (.leaf 3433 1651))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 3449 1122) (.leaf 3457 708)) (.fork (.leaf 3461 1453) (.leaf 3463 0))) (.fork (.fork (.leaf 3467 0) (.leaf 3469 1003)) (.fork (.leaf 3491 0) (.leaf 3499 0)))) (.fork (.fork (.fork (.leaf 3511 0) (.leaf 3517 596)) (.fork (.leaf 3527 0) (.leaf 3529 808))) (.fork (.fork (.leaf 3533 548) (.leaf 3539 0)) (.fork (.leaf 3541 852) (.leaf 3547 0)))))
    (.fork (.fork (.fork (.fork (.leaf 3557 943) (.leaf 3559 0)) (.fork (.leaf 3571 0) (.leaf 3581 364))) (.fork (.fork (.leaf 3583 0) (.leaf 3593 1153)) (.fork (.leaf 3607 0) (.leaf 3613 85)))) (.fork (.fork (.fork (.leaf 3617 1234) (.leaf 3623 0)) (.fork (.leaf 3631 0) (.leaf 3637 1027))) (.fork (.fork (.leaf 3643 0) (.leaf 3659 0)) (.fork (.leaf 3671 0) (.leaf 3673 994)))))))))))
    (.fork (.fork (.fork (.band 3677 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3677 1309) (.leaf 3691 0)) (.fork (.leaf 3697 1131) (.leaf 3701 1279))) (.fork (.fork (.leaf 3709 1609) (.leaf 3719 0)) (.fork (.leaf 3727 0) (.leaf 3733 851)))) (.fork (.fork (.fork (.leaf 3739 0) (.leaf 3761 604)) (.fork (.leaf 3767 0) (.leaf 3769 1445))) (.fork (.fork (.leaf 3779 0) (.leaf 3793 803)) (.fork (.leaf 3797 742) (.leaf 3803 0)))))
    (.fork (.fork (.fork (.fork (.leaf 3821 376) (.leaf 3823 0)) (.fork (.leaf 3833 361) (.leaf 3847 0))) (.fork (.fork (.leaf 3851 0) (.leaf 3853 1305)) (.fork (.leaf 3863 0) (.leaf 3877 502)))) (.fork (.fork (.fork (.leaf 3881 197) (.leaf 3889 454)) (.fork (.leaf 3907 0) (.leaf 3911 0))) (.fork (.fork (.leaf 3917 835) (.leaf 3919 0)) (.fork (.leaf 3923 0) (.leaf 3929 226))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 3931 0) (.leaf 3943 0)) (.fork (.leaf 3947 0) (.leaf 3967 0))) (.fork (.fork (.leaf 3989 481) (.leaf 4001 899)) (.fork (.leaf 4003 0) (.leaf 4007 0)))) (.fork (.fork (.fork (.leaf 4013 1230) (.leaf 4019 0)) (.fork (.leaf 4021 723) (.leaf 4027 0))) (.fork (.fork (.leaf 4049 884) (.leaf 4051 0)) (.fork (.leaf 4057 1857) (.leaf 4073 549)))))
    (.fork (.fork (.fork (.fork (.leaf 4079 0) (.leaf 4091 0)) (.fork (.leaf 4093 1059) (.leaf 4099 0))) (.fork (.fork (.leaf 4111 0) (.leaf 4127 0)) (.fork (.leaf 4129 895) (.leaf 4133 733)))) (.fork (.fork (.fork (.leaf 4139 0) (.leaf 4153 1643)) (.fork (.leaf 4157 1761) (.leaf 4159 0))) (.fork (.fork (.leaf 4177 457) (.leaf 4201 1154)) (.fork (.leaf 4211 0) (.leaf 4217 1911)))))))) (.band 4219 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 4219 0) (.leaf 4229 2082)) (.fork (.leaf 4231 0) (.leaf 4241 1044))) (.fork (.fork (.leaf 4243 0) (.leaf 4253 561)) (.fork (.leaf 4259 0) (.leaf 4261 721)))) (.fork (.fork (.fork (.leaf 4271 0) (.leaf 4273 1200)) (.fork (.leaf 4283 0) (.leaf 4289 528))) (.fork (.fork (.leaf 4297 1972) (.leaf 4327 0)) (.fork (.leaf 4337 886) (.leaf 4339 0)))))
    (.fork (.fork (.fork (.fork (.leaf 4349 608) (.leaf 4357 66)) (.fork (.leaf 4363 0) (.leaf 4373 1904))) (.fork (.fork (.leaf 4391 0) (.leaf 4397 505)) (.fork (.leaf 4409 332) (.leaf 4421 952)))) (.fork (.fork (.fork (.leaf 4423 0) (.leaf 4441 2146)) (.fork (.leaf 4447 0) (.leaf 4451 0))) (.fork (.fork (.leaf 4457 1880) (.leaf 4463 0)) (.fork (.leaf 4481 276) (.leaf 4483 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 4493 2213) (.leaf 4507 0)) (.fork (.leaf 4513 95) (.leaf 4517 1474))) (.fork (.fork (.leaf 4519 0) (.leaf 4523 0)) (.fork (.leaf 4547 0) (.leaf 4549 1260)))) (.fork (.fork (.fork (.leaf 4561 2205) (.leaf 4567 0)) (.fork (.leaf 4583 0) (.leaf 4591 0))) (.fork (.fork (.leaf 4597 2129) (.leaf 4603 0)) (.fork (.leaf 4621 152) (.leaf 4637 2044)))))
    (.fork (.fork (.fork (.fork (.leaf 4639 0) (.leaf 4643 0)) (.fork (.leaf 4649 1846) (.leaf 4651 0))) (.fork (.fork (.leaf 4657 1912) (.leaf 4663 0)) (.fork (.leaf 4673 1993) (.leaf 4679 0)))) (.fork (.fork (.fork (.leaf 4691 0) (.leaf 4703 0)) (.fork (.leaf 4721 1697) (.leaf 4723 0))) (.fork (.fork (.leaf 4729 1365) (.leaf 4733 897)) (.fork (.leaf 4751 0) (.leaf 4759 0))))))))) (.fork (.band 4783 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 4783 0) (.leaf 4787 0)) (.fork (.leaf 4789 1481) (.leaf 4793 1480))) (.fork (.fork (.leaf 4799 0) (.leaf 4801 1403)) (.fork (.leaf 4813 1868) (.leaf 4817 1291)))) (.fork (.fork (.fork (.leaf 4831 0) (.leaf 4861 493)) (.fork (.leaf 4871 0) (.leaf 4877 719))) (.fork (.fork (.leaf 4889 730) (.leaf 4903 0)) (.fork (.leaf 4909 1613) (.leaf 4919 0)))))
    (.fork (.fork (.fork (.fork (.leaf 4931 0) (.leaf 4933 1194)) (.fork (.leaf 4937 849) (.leaf 4943 0))) (.fork (.fork (.leaf 4951 0) (.leaf 4957 359)) (.fork (.leaf 4967 0) (.leaf 4969 1076)))) (.fork (.fork (.fork (.leaf 4973 223) (.leaf 4987 0)) (.fork (.leaf 4993 158) (.leaf 4999 0))) (.fork (.fork (.leaf 5003 0) (.leaf 5009 539)) (.fork (.leaf 5011 0) (.leaf 5021 1363))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 5023 0) (.leaf 5039 0)) (.fork (.leaf 5051 0) (.leaf 5059 0))) (.fork (.fork (.leaf 5077 858) (.leaf 5081 2412)) (.fork (.leaf 5087 0) (.leaf 5099 0)))) (.fork (.fork (.fork (.leaf 5101 101) (.leaf 5107 0)) (.fork (.leaf 5113 2025) (.leaf 5119 0))) (.fork (.fork (.leaf 5147 0) (.leaf 5153 227)) (.fork (.leaf 5167 0) (.leaf 5171 0)))))
    (.fork (.fork (.fork (.fork (.leaf 5179 0) (.leaf 5189 2446)) (.fork (.leaf 5197 1969) (.leaf 5209 2098))) (.fork (.fork (.leaf 5227 0) (.leaf 5231 0)) (.fork (.leaf 5233 2253) (.leaf 5237 369)))) (.fork (.fork (.fork (.leaf 5261 827) (.leaf 5273 944)) (.fork (.leaf 5279 0) (.leaf 5281 1673))) (.fork (.fork (.leaf 5297 2313) (.leaf 5303 0)) (.fork (.leaf 5309 1804) (.leaf 5323 0)))))))) (.band 5333 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 5333 2630) (.leaf 5347 0)) (.fork (.leaf 5351 0) (.leaf 5381 1739))) (.fork (.fork (.leaf 5387 0) (.leaf 5393 665)) (.fork (.leaf 5399 0) (.leaf 5407 0)))) (.fork (.fork (.fork (.leaf 5413 429) (.leaf 5417 368)) (.fork (.leaf 5419 0) (.leaf 5431 0))) (.fork (.fork (.leaf 5437 630) (.leaf 5441 2452)) (.fork (.leaf 5443 0) (.leaf 5449 635)))))
    (.fork (.fork (.fork (.fork (.leaf 5471 0) (.leaf 5477 74)) (.fork (.leaf 5479 0) (.leaf 5483 0))) (.fork (.fork (.leaf 5501 1115) (.leaf 5503 0)) (.fork (.leaf 5507 0) (.leaf 5519 0)))) (.fork (.fork (.fork (.leaf 5521 765) (.leaf 5527 0)) (.fork (.leaf 5531 0) (.leaf 5557 2478))) (.fork (.fork (.leaf 5563 0) (.leaf 5569 973)) (.fork (.leaf 5573 2017) (.leaf 5581 1437))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 5591 0) (.leaf 5623 0)) (.fork (.leaf 5639 0) (.leaf 5641 1429))) (.fork (.fork (.leaf 5647 0) (.leaf 5651 0)) (.fork (.leaf 5653 310) (.leaf 5657 1670)))) (.fork (.fork (.fork (.leaf 5659 0) (.leaf 5669 1046)) (.fork (.leaf 5683 0) (.leaf 5689 2124))) (.fork (.fork (.leaf 5693 1193) (.leaf 5701 385)) (.fork (.leaf 5711 0) (.leaf 5717 2416)))))
    (.fork (.fork (.fork (.fork (.leaf 5737 1126) (.leaf 5741 2378)) (.fork (.leaf 5743 0) (.leaf 5749 806))) (.fork (.fork (.leaf 5779 0) (.leaf 5783 0)) (.fork (.leaf 5791 0) (.leaf 5801 1145)))) (.fork (.fork (.fork (.leaf 5807 0) (.leaf 5813 796)) (.fork (.leaf 5821 1242) (.leaf 5827 0))) (.fork (.fork (.leaf 5839 0) (.leaf 5843 0)) (.fork (.leaf 5849 2839) (.leaf 5851 0)))))))))) (.fork (.fork (.band 5857 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 5857 1310) (.leaf 5861 754)) (.fork (.leaf 5867 0) (.leaf 5869 1042))) (.fork (.fork (.leaf 5879 0) (.leaf 5881 1098)) (.fork (.leaf 5897 543) (.leaf 5903 0)))) (.fork (.fork (.fork (.leaf 5923 0) (.leaf 5927 0)) (.fork (.leaf 5939 0) (.leaf 5953 2403))) (.fork (.fork (.leaf 5981 1317) (.leaf 5987 0)) (.fork (.leaf 6007 0) (.leaf 6011 0)))))
    (.fork (.fork (.fork (.fork (.leaf 6029 1801) (.leaf 6037 2652)) (.fork (.leaf 6043 0) (.leaf 6047 0))) (.fork (.fork (.leaf 6053 2832) (.leaf 6067 0)) (.fork (.leaf 6073 2524) (.leaf 6079 0)))) (.fork (.fork (.fork (.leaf 6089 455) (.leaf 6091 0)) (.fork (.leaf 6101 247) (.leaf 6113 1089))) (.fork (.fork (.leaf 6121 2583) (.leaf 6131 0)) (.fork (.leaf 6133 865) (.leaf 6143 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 6151 0) (.leaf 6163 0)) (.fork (.leaf 6173 2447) (.leaf 6197 2007))) (.fork (.fork (.leaf 6199 0) (.leaf 6203 0)) (.fork (.leaf 6211 0) (.leaf 6217 2372)))) (.fork (.fork (.fork (.leaf 6221 1121) (.leaf 6229 1451)) (.fork (.leaf 6247 0) (.leaf 6257 1584))) (.fork (.fork (.leaf 6263 0) (.leaf 6269 1523)) (.fork (.leaf 6271 0) (.leaf 6277 1033)))))
    (.fork (.fork (.fork (.fork (.leaf 6287 0) (.leaf 6299 0)) (.fork (.leaf 6301 2184) (.leaf 6311 0))) (.fork (.fork (.leaf 6317 1963) (.leaf 6323 0)) (.fork (.leaf 6329 2219) (.leaf 6337 178)))) (.fork (.fork (.fork (.leaf 6343 0) (.leaf 6353 1392)) (.fork (.leaf 6359 0) (.leaf 6361 1751))) (.fork (.fork (.leaf 6367 0) (.leaf 6373 1879)) (.fork (.leaf 6379 0) (.leaf 6389 2092)))))))) (.band 6397 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 6397 1302) (.leaf 6421 825)) (.fork (.leaf 6427 0) (.leaf 6449 1854))) (.fork (.fork (.leaf 6451 0) (.leaf 6469 2977)) (.fork (.leaf 6473 1808) (.leaf 6481 729)))) (.fork (.fork (.fork (.leaf 6491 0) (.leaf 6521 2364)) (.fork (.leaf 6529 2311) (.leaf 6547 0))) (.fork (.fork (.leaf 6551 0) (.leaf 6553 3186)) (.fork (.leaf 6563 0) (.leaf 6569 3038)))))
    (.fork (.fork (.fork (.fork (.leaf 6571 0) (.leaf 6577 1624)) (.fork (.leaf 6581 2727) (.leaf 6599 0))) (.fork (.fork (.leaf 6607 0) (.leaf 6619 0)) (.fork (.leaf 6637 2828) (.leaf 6653 752)))) (.fork (.fork (.fork (.leaf 6659 0) (.leaf 6661 658)) (.fork (.leaf 6673 2437) (.leaf 6679 0))) (.fork (.fork (.leaf 6689 2759) (.leaf 6691 0)) (.fork (.leaf 6701 1721) (.leaf 6703 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 6709 2150) (.leaf 6719 0)) (.fork (.leaf 6733 2217) (.leaf 6737 2393))) (.fork (.fork (.leaf 6761 1775) (.leaf 6763 0)) (.fork (.leaf 6779 0) (.leaf 6781 995)))) (.fork (.fork (.fork (.leaf 6791 0) (.leaf 6793 709)) (.fork (.leaf 6803 0) (.leaf 6823 0))) (.fork (.fork (.leaf 6827 0) (.leaf 6829 1596)) (.fork (.leaf 6833 1307) (.leaf 6841 1625)))))
    (.fork (.fork (.fork (.fork (.leaf 6857 1348) (.leaf 6863 0)) (.fork (.leaf 6869 998) (.leaf 6871 0))) (.fork (.fork (.leaf 6883 0) (.leaf 6899 0)) (.fork (.leaf 6907 0) (.leaf 6911 0)))) (.fork (.fork (.fork (.leaf 6917 263) (.leaf 6947 0)) (.fork (.leaf 6949 932) (.leaf 6959 0))) (.fork (.fork (.leaf 6961 344) (.leaf 6967 0)) (.fork (.leaf 6971 0) (.leaf 6977 2063))))))))) (.fork (.band 6983 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 6983 0) (.leaf 6991 0)) (.fork (.leaf 6997 1796) (.leaf 7001 1198))) (.fork (.fork (.leaf 7013 2480) (.leaf 7019 0)) (.fork (.leaf 7027 0) (.leaf 7039 0)))) (.fork (.fork (.fork (.leaf 7043 0) (.leaf 7057 84)) (.fork (.leaf 7069 188) (.leaf 7079 0))) (.fork (.fork (.leaf 7103 0) (.leaf 7109 304)) (.fork (.leaf 7121 778) (.leaf 7127 0)))))
    (.fork (.fork (.fork (.fork (.leaf 7129 267) (.leaf 7151 0)) (.fork (.leaf 7159 0) (.leaf 7177 1965))) (.fork (.fork (.leaf 7187 0) (.leaf 7193 967)) (.fork (.leaf 7207 0) (.leaf 7211 0)))) (.fork (.fork (.fork (.leaf 7213 1999) (.leaf 7219 0)) (.fork (.leaf 7229 3572) (.leaf 7237 2502))) (.fork (.fork (.leaf 7243 0) (.leaf 7247 0)) (.fork (.leaf 7253 2211) (.leaf 7283 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 7297 3553) (.leaf 7307 0)) (.fork (.leaf 7309 2717) (.leaf 7321 121))) (.fork (.fork (.leaf 7331 0) (.leaf 7333 2909)) (.fork (.leaf 7349 2061) (.leaf 7351 0)))) (.fork (.fork (.fork (.leaf 7369 607) (.leaf 7393 2361)) (.fork (.leaf 7411 0) (.leaf 7417 2737))) (.fork (.fork (.leaf 7433 983) (.leaf 7451 0)) (.fork (.leaf 7457 1275) (.leaf 7459 0)))))
    (.fork (.fork (.fork (.fork (.leaf 7477 1652) (.leaf 7481 1408)) (.fork (.leaf 7487 0) (.leaf 7489 1591))) (.fork (.fork (.leaf 7499 0) (.leaf 7507 0)) (.fork (.leaf 7517 3409) (.leaf 7523 0)))) (.fork (.fork (.fork (.leaf 7529 2445) (.leaf 7537 1049)) (.fork (.leaf 7541 2867) (.leaf 7547 0))) (.fork (.fork (.leaf 7549 2931) (.leaf 7559 0)) (.fork (.leaf 7561 2923) (.leaf 7573 3743)))))))) (.fork (.band 7577 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 7577 1540) (.leaf 7583 0)) (.fork (.leaf 7589 3270) (.leaf 7591 0))) (.fork (.fork (.leaf 7603 0) (.leaf 7607 0)) (.fork (.leaf 7621 2038) (.leaf 7639 0)))) (.fork (.fork (.fork (.leaf 7643 0) (.leaf 7649 2363)) (.fork (.leaf 7669 2292) (.leaf 7673 277))) (.fork (.fork (.leaf 7681 3383) (.leaf 7687 0)) (.fork (.leaf 7691 0) (.leaf 7699 0)))))
    (.fork (.fork (.fork (.fork (.leaf 7703 0) (.leaf 7717 2953)) (.fork (.leaf 7723 0) (.leaf 7727 0))) (.fork (.fork (.leaf 7741 3199) (.leaf 7753 2555)) (.fork (.leaf 7757 812) (.leaf 7759 0)))) (.fork (.fork (.fork (.leaf 7789 3378) (.leaf 7793 2214)) (.fork (.leaf 7817 2564) (.leaf 7823 0))) (.fork (.fork (.leaf 7829 2037) (.leaf 7841 198)) (.fork (.leaf 7853 1759) (.leaf 7867 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 7873 3590) (.leaf 7877 320)) (.fork (.leaf 7879 0) (.leaf 7883 0))) (.fork (.fork (.leaf 7901 3346) (.leaf 7907 0)) (.fork (.leaf 7919 0) (.leaf 7927 0)))) (.fork (.fork (.fork (.leaf 7933 2950) (.leaf 7937 1962)) (.fork (.leaf 7949 679) (.leaf 7951 0))) (.fork (.fork (.leaf 7963 0) (.leaf 7993 2110)) (.fork (.leaf 8009 283) (.leaf 8011 0)))))
    (.fork (.fork (.fork (.fork (.leaf 8017 1813) (.leaf 8039 0)) (.fork (.leaf 8053 370) (.leaf 8059 0))) (.fork (.fork (.leaf 8069 2732) (.leaf 8081 3940)) (.fork (.leaf 8087 0) (.leaf 8089 2293)))) (.fork (.fork (.fork (.leaf 8093 3060) (.leaf 8101 90)) (.fork (.leaf 8111 0) (.leaf 8117 1733))) (.fork (.fork (.leaf 8123 0) (.leaf 8147 0)) (.fork (.leaf 8161 202) (.leaf 8167 0)))))))) (.band 8171 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 8171 0) (.leaf 8179 0)) (.fork (.leaf 8191 0) (.leaf 8209 1939))) (.fork (.fork (.leaf 8219 0) (.leaf 8221 3745)) (.fork (.leaf 8231 0) (.leaf 8233 856)))) (.fork (.fork (.fork (.leaf 8237 287) (.leaf 8243 0)) (.fork (.leaf 8263 0) (.leaf 8269 643))) (.fork (.fork (.leaf 8273 2162) (.leaf 8287 0)) (.fork (.leaf 8291 0) (.leaf 8293 531)))))
    (.fork (.fork (.fork (.fork (.leaf 8297 2097) (.leaf 8311 0)) (.fork (.leaf 8317 1371) (.leaf 8329 1443))) (.fork (.fork (.leaf 8353 2688) (.leaf 8363 0)) (.fork (.leaf 8369 666) (.leaf 8377 330)))) (.fork (.fork (.fork (.leaf 8387 0) (.leaf 8389 3449)) (.fork (.leaf 8419 0) (.leaf 8423 0))) (.fork (.fork (.leaf 8429 2190) (.leaf 8431 0)) (.fork (.leaf 8443 0) (.leaf 8447 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 8461 1786) (.leaf 8467 0)) (.fork (.leaf 8501 4020) (.leaf 8513 1203))) (.fork (.fork (.leaf 8521 2606) (.leaf 8527 0)) (.fork (.leaf 8537 1595) (.leaf 8539 0)))) (.fork (.fork (.fork (.leaf 8543 0) (.leaf 8563 0)) (.fork (.leaf 8573 2195) (.leaf 8581 131))) (.fork (.fork (.leaf 8597 2318) (.leaf 8599 0)) (.fork (.leaf 8609 1830) (.leaf 8623 0)))))
    (.fork (.fork (.fork (.fork (.leaf 8627 0) (.leaf 8629 4123)) (.fork (.leaf 8641 1583) (.leaf 8647 0))) (.fork (.fork (.leaf 8663 0) (.leaf 8669 3876)) (.fork (.leaf 8677 3963) (.leaf 8681 3911)))) (.fork (.fork (.fork (.leaf 8689 4061) (.leaf 8693 4048)) (.fork (.leaf 8699 0) (.leaf 8707 0))) (.fork (.fork (.leaf 8713 3279) (.leaf 8719 0)) (.fork (.leaf 8731 0) (.leaf 8737 4264)))))))))))))
    (.fork (.fork (.fork (.fork (.band 8741 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 8741 3320) (.leaf 8747 0)) (.fork (.leaf 8753 2569) (.leaf 8761 468))) (.fork (.fork (.leaf 8779 0) (.leaf 8783 0)) (.fork (.leaf 8803 0) (.leaf 8807 0)))) (.fork (.fork (.fork (.leaf 8819 0) (.leaf 8821 297)) (.fork (.leaf 8831 0) (.leaf 8837 94))) (.fork (.fork (.leaf 8839 0) (.leaf 8849 2994)) (.fork (.leaf 8861 1791) (.leaf 8863 0)))))
    (.fork (.fork (.fork (.fork (.leaf 8867 0) (.leaf 8887 0)) (.fork (.leaf 8893 2851) (.leaf 8923 0))) (.fork (.fork (.leaf 8929 3424) (.leaf 8933 762)) (.fork (.leaf 8941 3080) (.leaf 8951 0)))) (.fork (.fork (.fork (.leaf 8963 0) (.leaf 8969 510)) (.fork (.leaf 8971 0) (.leaf 8999 0))) (.fork (.fork (.leaf 9001 1237) (.leaf 9007 0)) (.fork (.leaf 9011 0) (.leaf 9013 1658))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 9029 4467) (.leaf 9041 2284)) (.fork (.leaf 9043 0) (.leaf 9049 1362))) (.fork (.fork (.leaf 9059 0) (.leaf 9067 0)) (.fork (.leaf 9091 0) (.leaf 9103 0)))) (.fork (.fork (.fork (.leaf 9109 1986) (.leaf 9127 0)) (.fork (.leaf 9133 3732) (.leaf 9137 1286))) (.fork (.fork (.leaf 9151 0) (.leaf 9157 2203)) (.fork (.leaf 9161 3125) (.leaf 9173 2514)))))
    (.fork (.fork (.fork (.fork (.leaf 9181 303) (.leaf 9187 0)) (.fork (.leaf 9199 0) (.leaf 9203 0))) (.fork (.fork (.leaf 9209 346) (.leaf 9221 3300)) (.fork (.leaf 9227 0) (.leaf 9239 0)))) (.fork (.fork (.fork (.leaf 9241 1829) (.leaf 9257 1097)) (.fork (.leaf 9277 888) (.leaf 9281 586))) (.fork (.fork (.leaf 9283 0) (.leaf 9293 482)) (.fork (.leaf 9311 0) (.leaf 9319 0)))))))) (.band 9323 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 9323 0) (.leaf 9337 3404)) (.fork (.leaf 9341 2638) (.leaf 9343 0))) (.fork (.fork (.leaf 9349 3641) (.leaf 9371 0)) (.fork (.leaf 9377 2848) (.leaf 9391 0)))) (.fork (.fork (.fork (.leaf 9397 1852) (.leaf 9403 0)) (.fork (.leaf 9413 4658) (.leaf 9419 0))) (.fork (.fork (.leaf 9421 2301) (.leaf 9431 0)) (.fork (.leaf 9433 1014) (.leaf 9437 830)))))
    (.fork (.fork (.fork (.fork (.leaf 9439 0) (.leaf 9461 1510)) (.fork (.leaf 9463 0) (.leaf 9467 0))) (.fork (.fork (.leaf 9473 1172) (.leaf 9479 0)) (.fork (.leaf 9491 0) (.leaf 9497 624)))) (.fork (.fork (.fork (.leaf 9511 0) (.leaf 9521 2140)) (.fork (.leaf 9533 1977) (.leaf 9539 0))) (.fork (.fork (.leaf 9547 0) (.leaf 9551 0)) (.fork (.leaf 9587 0) (.leaf 9601 404))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 9613 3237) (.leaf 9619 0)) (.fork (.leaf 9623 0) (.leaf 9629 3832))) (.fork (.fork (.leaf 9631 0) (.leaf 9643 0)) (.fork (.leaf 9649 845) (.leaf 9661 139)))) (.fork (.fork (.fork (.leaf 9677 1338) (.leaf 9679 0)) (.fork (.leaf 9689 2212) (.leaf 9697 1557))) (.fork (.fork (.leaf 9719 0) (.leaf 9721 4406)) (.fork (.leaf 9733 2709) (.leaf 9739 0)))))
    (.fork (.fork (.fork (.fork (.leaf 9743 0) (.leaf 9749 356)) (.fork (.leaf 9767 0) (.leaf 9769 4774))) (.fork (.fork (.leaf 9781 1195) (.leaf 9787 0)) (.fork (.leaf 9791 0) (.leaf 9803 0)))) (.fork (.fork (.fork (.leaf 9811 0) (.leaf 9817 2479)) (.fork (.leaf 9829 1304) (.leaf 9833 534))) (.fork (.fork (.leaf 9839 0) (.leaf 9851 0)) (.fork (.leaf 9857 222) (.leaf 9859 0))))))))) (.fork (.band 9871 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 9871 0) (.leaf 9883 0)) (.fork (.leaf 9887 0) (.leaf 9901 1000))) (.fork (.fork (.leaf 9907 0) (.leaf 9923 0)) (.fork (.leaf 9929 2102) (.leaf 9931 0)))) (.fork (.fork (.fork (.leaf 9941 141) (.leaf 9949 2543)) (.fork (.leaf 9967 0) (.leaf 9973 2798))) (.fork (.fork (.leaf 10007 0) (.leaf 10009 3303)) (.fork (.leaf 10037 3271) (.leaf 10039 0)))))
    (.fork (.fork (.fork (.fork (.leaf 10061 4602) (.leaf 10067 0)) (.fork (.leaf 10069 4630) (.leaf 10079 0))) (.fork (.fork (.leaf 10091 0) (.leaf 10093 2388)) (.fork (.leaf 10099 0) (.leaf 10103 0)))) (.fork (.fork (.fork (.leaf 10111 0) (.leaf 10133 1758)) (.fork (.leaf 10139 0) (.leaf 10141 1313))) (.fork (.fork (.leaf 10151 0) (.leaf 10159 0)) (.fork (.leaf 10163 0) (.leaf 10169 2339))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 10177 3286) (.leaf 10181 1500)) (.fork (.leaf 10193 4729) (.leaf 10211 0))) (.fork (.fork (.leaf 10223 0) (.leaf 10243 0)) (.fork (.leaf 10247 0) (.leaf 10253 1236)))) (.fork (.fork (.fork (.leaf 10259 0) (.leaf 10267 0)) (.fork (.leaf 10271 0) (.leaf 10273 591))) (.fork (.fork (.leaf 10289 4836) (.leaf 10301 1020)) (.fork (.leaf 10303 0) (.leaf 10313 1681)))))
    (.fork (.fork (.fork (.fork (.leaf 10321 3151) (.leaf 10331 0)) (.fork (.leaf 10333 3058) (.leaf 10337 2747))) (.fork (.fork (.leaf 10343 0) (.leaf 10357 4517)) (.fork (.leaf 10369 4278) (.leaf 10391 0)))) (.fork (.fork (.fork (.leaf 10399 0) (.leaf 10427 0)) (.fork (.leaf 10429 4192) (.leaf 10433 323))) (.fork (.fork (.leaf 10453 2972) (.leaf 10457 1967)) (.fork (.leaf 10459 0) (.leaf 10463 0)))))))) (.band 10477 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 10477 2011) (.leaf 10487 0)) (.fork (.leaf 10499 0) (.leaf 10501 1284))) (.fork (.fork (.leaf 10513 145) (.leaf 10529 1369)) (.fork (.leaf 10531 0) (.leaf 10559 0)))) (.fork (.fork (.fork (.leaf 10567 0) (.leaf 10589 2740)) (.fork (.leaf 10597 804) (.leaf 10601 525))) (.fork (.fork (.leaf 10607 0) (.leaf 10613 5255)) (.fork (.leaf 10627 0) (.leaf 10631 0)))))
    (.fork (.fork (.fork (.fork (.leaf 10639 0) (.leaf 10651 0)) (.fork (.leaf 10657 2499) (.leaf 10663 0))) (.fork (.fork (.leaf 10667 0) (.leaf 10687 0)) (.fork (.leaf 10691 0) (.leaf 10709 3223)))) (.fork (.fork (.fork (.leaf 10711 0) (.leaf 10723 0)) (.fork (.leaf 10729 3970) (.leaf 10733 518))) (.fork (.fork (.leaf 10739 0) (.leaf 10753 4489)) (.fork (.leaf 10771 0) (.leaf 10781 2370))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 10789 4883) (.leaf 10799 0)) (.fork (.leaf 10831 0) (.leaf 10837 3410))) (.fork (.fork (.leaf 10847 0) (.leaf 10853 2573)) (.fork (.leaf 10859 0) (.leaf 10861 2657)))) (.fork (.fork (.fork (.leaf 10867 0) (.leaf 10883 0)) (.fork (.leaf 10889 5037) (.leaf 10891 0))) (.fork (.fork (.leaf 10903 0) (.leaf 10909 2060)) (.fork (.leaf 10937 1998) (.leaf 10939 0)))))
    (.fork (.fork (.fork (.fork (.leaf 10949 3873) (.leaf 10957 3542)) (.fork (.leaf 10973 5039) (.leaf 10979 0))) (.fork (.fork (.leaf 10987 0) (.leaf 10993 2123)) (.fork (.leaf 11003 0) (.leaf 11027 0)))) (.fork (.fork (.fork (.leaf 11047 0) (.leaf 11057 3355)) (.fork (.leaf 11059 0) (.leaf 11069 4819))) (.fork (.fork (.leaf 11071 0) (.leaf 11083 0)) (.fork (.leaf 11087 0) (.leaf 11093 1508)))))))))) (.fork (.fork (.band 11113 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 11113 4475) (.leaf 11117 4008)) (.fork (.leaf 11119 0) (.leaf 11131 0))) (.fork (.fork (.leaf 11149 1559) (.leaf 11159 0)) (.fork (.leaf 11161 4045) (.leaf 11171 0)))) (.fork (.fork (.fork (.leaf 11173 3456) (.leaf 11177 1182)) (.fork (.leaf 11197 3938) (.leaf 11213 1505))) (.fork (.fork (.leaf 11239 0) (.leaf 11243 0)) (.fork (.leaf 11251 0) (.leaf 11257 541)))))
    (.fork (.fork (.fork (.fork (.leaf 11261 2231) (.leaf 11273 4043)) (.fork (.leaf 11279 0) (.leaf 11287 0))) (.fork (.fork (.leaf 11299 0) (.leaf 11311 0)) (.fork (.leaf 11317 5018) (.leaf 11321 532)))) (.fork (.fork (.fork (.leaf 11329 238) (.leaf 11351 0)) (.fork (.leaf 11353 4150) (.leaf 11369 3070))) (.fork (.fork (.leaf 11383 0) (.leaf 11393 1217)) (.fork (.leaf 11399 0) (.leaf 11411 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 11423 0) (.leaf 11437 4259)) (.fork (.leaf 11443 0) (.leaf 11447 0))) (.fork (.fork (.leaf 11467 0) (.leaf 11471 0)) (.fork (.leaf 11483 0) (.leaf 11489 625)))) (.fork (.fork (.fork (.leaf 11491 0) (.leaf 11497 1594)) (.fork (.leaf 11503 0) (.leaf 11519 0))) (.fork (.fork (.leaf 11527 0) (.leaf 11549 3454)) (.fork (.leaf 11551 0) (.leaf 11579 0)))))
    (.fork (.fork (.fork (.fork (.leaf 11587 0) (.leaf 11593 975)) (.fork (.leaf 11597 4267) (.leaf 11617 5688))) (.fork (.fork (.leaf 11621 5541) (.leaf 11633 3275)) (.fork (.leaf 11657 4820) (.leaf 11677 551)))) (.fork (.fork (.fork (.leaf 11681 4556) (.leaf 11689 4654)) (.fork (.leaf 11699 0) (.leaf 11701 446))) (.fork (.fork (.leaf 11717 2374) (.leaf 11719 0)) (.fork (.leaf 11731 0) (.leaf 11743 0)))))))) (.band 11777 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 11777 5322) (.leaf 11779 0)) (.fork (.leaf 11783 0) (.leaf 11789 4546))) (.fork (.fork (.leaf 11801 5608) (.leaf 11807 0)) (.fork (.leaf 11813 3014) (.leaf 11821 4071)))) (.fork (.fork (.fork (.leaf 11827 0) (.leaf 11831 0)) (.fork (.leaf 11833 2739) (.leaf 11839 0))) (.fork (.fork (.leaf 11863 0) (.leaf 11867 0)) (.fork (.leaf 11887 0) (.leaf 11897 2947)))))
    (.fork (.fork (.fork (.fork (.leaf 11903 0) (.leaf 11909 4051)) (.fork (.leaf 11923 0) (.leaf 11927 0))) (.fork (.fork (.leaf 11933 3792) (.leaf 11939 0)) (.fork (.leaf 11941 5530) (.leaf 11953 2103)))) (.fork (.fork (.fork (.leaf 11959 0) (.leaf 11969 3129)) (.fork (.leaf 11971 0) (.leaf 11981 1209))) (.fork (.fork (.leaf 11987 0) (.leaf 12007 0)) (.fork (.leaf 12011 0) (.leaf 12037 3417))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 12041 347) (.leaf 12043 0)) (.fork (.leaf 12049 2639) (.leaf 12071 0))) (.fork (.fork (.leaf 12073 2181) (.leaf 12097 1873)) (.fork (.leaf 12101 110) (.leaf 12107 0)))) (.fork (.fork (.fork (.leaf 12109 4073) (.leaf 12113 3496)) (.fork (.leaf 12119 0) (.leaf 12143 0))) (.fork (.fork (.leaf 12149 5191) (.leaf 12157 706)) (.fork (.leaf 12161 4993) (.leaf 12163 0)))))
    (.fork (.fork (.fork (.fork (.leaf 12197 4718) (.leaf 12203 0)) (.fork (.leaf 12211 0) (.leaf 12227 0))) (.fork (.fork (.leaf 12239 0) (.leaf 12241 892)) (.fork (.leaf 12251 0) (.leaf 12253 2282)))) (.fork (.fork (.fork (.leaf 12263 0) (.leaf 12269 1896)) (.fork (.leaf 12277 4277) (.leaf 12281 5521))) (.fork (.fork (.leaf 12289 1479) (.leaf 12301 248)) (.fork (.leaf 12323 0) (.leaf 12329 4162))))))))) (.fork (.band 12343 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 12343 0) (.leaf 12347 0)) (.fork (.leaf 12373 3243) (.leaf 12377 3673))) (.fork (.fork (.leaf 12379 0) (.leaf 12391 0)) (.fork (.leaf 12401 6076) (.leaf 12409 1897)))) (.fork (.fork (.fork (.leaf 12413 4686) (.leaf 12421 1231)) (.fork (.leaf 12433 2567) (.leaf 12437 3327))) (.fork (.fork (.leaf 12451 0) (.leaf 12457 5714)) (.fork (.leaf 12473 1166) (.leaf 12479 0)))))
    (.fork (.fork (.fork (.fork (.leaf 12487 0) (.leaf 12491 0)) (.fork (.leaf 12497 3965) (.leaf 12503 0))) (.fork (.fork (.leaf 12511 0) (.leaf 12517 902)) (.fork (.leaf 12527 0) (.leaf 12539 0)))) (.fork (.fork (.fork (.leaf 12541 2394) (.leaf 12547 0)) (.fork (.leaf 12553 4147) (.leaf 12569 5050))) (.fork (.fork (.leaf 12577 793) (.leaf 12583 0)) (.fork (.leaf 12589 6014) (.leaf 12601 6175))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 12611 0) (.leaf 12613 1608)) (.fork (.leaf 12619 0) (.leaf 12637 5554))) (.fork (.fork (.leaf 12641 159) (.leaf 12647 0)) (.fork (.leaf 12653 5093) (.leaf 12659 0)))) (.fork (.fork (.fork (.leaf 12671 0) (.leaf 12689 2344)) (.fork (.leaf 12697 1720) (.leaf 12703 0))) (.fork (.fork (.leaf 12713 4881) (.leaf 12721 5730)) (.fork (.leaf 12739 0) (.leaf 12743 0)))))
    (.fork (.fork (.fork (.fork (.leaf 12757 2287) (.leaf 12763 0)) (.fork (.leaf 12781 4690) (.leaf 12791 0))) (.fork (.fork (.leaf 12799 0) (.leaf 12809 2177)) (.fork (.leaf 12821 2016) (.leaf 12823 0)))) (.fork (.fork (.fork (.leaf 12829 6181) (.leaf 12841 4568)) (.fork (.leaf 12853 5639) (.leaf 12889 4416))) (.fork (.fork (.leaf 12893 3735) (.leaf 12899 0)) (.fork (.leaf 12907 0) (.leaf 12911 0)))))))) (.band 12917 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 12917 3778) (.leaf 12919 0)) (.fork (.leaf 12923 0) (.leaf 12941 2235))) (.fork (.fork (.leaf 12953 1548) (.leaf 12959 0)) (.fork (.leaf 12967 0) (.leaf 12973 5157)))) (.fork (.fork (.fork (.leaf 12979 0) (.leaf 12983 0)) (.fork (.leaf 13001 2907) (.leaf 13003 0))) (.fork (.fork (.leaf 13007 0) (.leaf 13009 2817)) (.fork (.leaf 13033 4224) (.leaf 13037 1914)))))
    (.fork (.fork (.fork (.fork (.leaf 13043 0) (.leaf 13049 976)) (.fork (.leaf 13063 0) (.leaf 13093 5098))) (.fork (.fork (.leaf 13099 0) (.leaf 13103 0)) (.fork (.leaf 13109 4455) (.leaf 13121 6354)))) (.fork (.fork (.fork (.leaf 13127 0) (.leaf 13147 0)) (.fork (.leaf 13151 0) (.leaf 13159 0))) (.fork (.fork (.leaf 13163 0) (.leaf 13171 0)) (.fork (.leaf 13177 363) (.leaf 13183 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 13187 0) (.leaf 13217 2160)) (.fork (.leaf 13219 0) (.leaf 13229 6557))) (.fork (.fork (.leaf 13241 3339) (.leaf 13249 928)) (.fork (.leaf 13259 0) (.leaf 13267 0)))) (.fork (.fork (.fork (.leaf 13291 0) (.leaf 13297 2692)) (.fork (.leaf 13309 1878) (.leaf 13313 258))) (.fork (.fork (.leaf 13327 0) (.leaf 13331 0)) (.fork (.leaf 13337 1189) (.leaf 13339 0)))))
    (.fork (.fork (.fork (.fork (.leaf 13367 0) (.leaf 13381 5070)) (.fork (.leaf 13397 904) (.leaf 13399 0))) (.fork (.fork (.leaf 13411 0) (.leaf 13417 6579)) (.fork (.leaf 13421 4785) (.leaf 13441 4341)))) (.fork (.fork (.fork (.leaf 13451 0) (.leaf 13457 116)) (.fork (.leaf 13463 0) (.leaf 13469 367))) (.fork (.fork (.leaf 13477 5949) (.leaf 13487 0)) (.fork (.leaf 13499 0) (.leaf 13513 626)))))))))))
    (.fork (.fork (.fork (.band 13523 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 13523 0) (.leaf 13537 1517)) (.fork (.leaf 13553 480) (.leaf 13567 0))) (.fork (.fork (.leaf 13577 2458) (.leaf 13591 0)) (.fork (.leaf 13597 2169) (.leaf 13613 165)))) (.fork (.fork (.fork (.leaf 13619 0) (.leaf 13627 0)) (.fork (.leaf 13633 2069) (.leaf 13649 1005))) (.fork (.fork (.leaf 13669 5927) (.leaf 13679 0)) (.fork (.leaf 13681 3656) (.leaf 13687 0)))))
    (.fork (.fork (.fork (.fork (.leaf 13691 0) (.leaf 13693 6788)) (.fork (.leaf 13697 6309) (.leaf 13709 5603))) (.fork (.fork (.leaf 13711 0) (.leaf 13721 5625)) (.fork (.leaf 13723 0) (.leaf 13729 262)))) (.fork (.fork (.fork (.leaf 13751 0) (.leaf 13757 2418)) (.fork (.leaf 13759 0) (.leaf 13763 0))) (.fork (.fork (.leaf 13781 6389) (.leaf 13789 4125)) (.fork (.leaf 13799 0) (.leaf 13807 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 13829 424) (.leaf 13831 0)) (.fork (.leaf 13841 2263) (.leaf 13859 0))) (.fork (.fork (.leaf 13873 2954) (.leaf 13877 6644)) (.fork (.leaf 13879 0) (.leaf 13883 0)))) (.fork (.fork (.fork (.leaf 13901 3747) (.leaf 13903 0)) (.fork (.leaf 13907 0) (.leaf 13913 373))) (.fork (.fork (.leaf 13921 3135) (.leaf 13931 0)) (.fork (.leaf 13933 4605) (.leaf 13963 0)))))
    (.fork (.fork (.fork (.fork (.leaf 13967 0) (.leaf 13997 5779)) (.fork (.leaf 13999 0) (.leaf 14009 4507))) (.fork (.fork (.leaf 14011 0) (.leaf 14029 1092)) (.fork (.leaf 14033 1446) (.leaf 14051 0)))) (.fork (.fork (.fork (.leaf 14057 926) (.leaf 14071 0)) (.fork (.leaf 14081 6191) (.leaf 14083 0))) (.fork (.fork (.leaf 14087 0) (.leaf 14107 0)) (.fork (.leaf 14143 0) (.leaf 14149 6595)))))))) (.band 14153 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 14153 4629) (.leaf 14159 0)) (.fork (.leaf 14173 1938) (.leaf 14177 3574))) (.fork (.fork (.leaf 14197 2386) (.leaf 14207 0)) (.fork (.leaf 14221 1622) (.leaf 14243 0)))) (.fork (.fork (.fork (.leaf 14249 2230) (.leaf 14251 0)) (.fork (.leaf 14281 169) (.leaf 14293 5751))) (.fork (.fork (.leaf 14303 0) (.leaf 14321 1610)) (.fork (.leaf 14323 0) (.leaf 14327 0)))))
    (.fork (.fork (.fork (.fork (.leaf 14341 6534) (.leaf 14347 0)) (.fork (.leaf 14369 6104) (.leaf 14387 0))) (.fork (.fork (.leaf 14389 5208) (.leaf 14401 120)) (.fork (.leaf 14407 0) (.leaf 14411 0)))) (.fork (.fork (.fork (.leaf 14419 0) (.leaf 14423 0)) (.fork (.leaf 14431 0) (.leaf 14437 5333))) (.fork (.fork (.leaf 14447 0) (.leaf 14449 2047)) (.fork (.leaf 14461 770) (.leaf 14479 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 14489 434) (.leaf 14503 0)) (.fork (.leaf 14519 0) (.leaf 14533 4501))) (.fork (.fork (.leaf 14537 4053) (.leaf 14543 0)) (.fork (.leaf 14549 4069) (.leaf 14551 0)))) (.fork (.fork (.fork (.leaf 14557 3748) (.leaf 14561 734)) (.fork (.leaf 14563 0) (.leaf 14591 0))) (.fork (.fork (.leaf 14593 4663) (.leaf 14621 171)) (.fork (.leaf 14627 0) (.leaf 14629 1577)))))
    (.fork (.fork (.fork (.fork (.leaf 14633 5819) (.leaf 14639 0)) (.fork (.leaf 14653 4346) (.leaf 14657 3634))) (.fork (.fork (.leaf 14669 383) (.leaf 14683 0)) (.fork (.leaf 14699 0) (.leaf 14713 1383)))) (.fork (.fork (.fork (.leaf 14717 1249) (.leaf 14723 0)) (.fork (.leaf 14731 0) (.leaf 14737 619))) (.fork (.fork (.leaf 14741 1462) (.leaf 14747 0)) (.fork (.leaf 14753 4083) (.leaf 14759 0))))))))) (.fork (.band 14767 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 14767 0) (.leaf 14771 0)) (.fork (.leaf 14779 0) (.leaf 14783 0))) (.fork (.fork (.leaf 14797 272) (.leaf 14813 3322)) (.fork (.leaf 14821 2670) (.leaf 14827 0)))) (.fork (.fork (.fork (.leaf 14831 0) (.leaf 14843 0)) (.fork (.leaf 14851 0) (.leaf 14867 0))) (.fork (.fork (.leaf 14869 3116) (.leaf 14879 0)) (.fork (.leaf 14887 0) (.leaf 14891 0)))))
    (.fork (.fork (.fork (.fork (.leaf 14897 6525) (.leaf 14923 0)) (.fork (.leaf 14929 5847) (.leaf 14939 0))) (.fork (.fork (.leaf 14947 0) (.leaf 14951 0)) (.fork (.leaf 14957 4657) (.leaf 14969 4932)))) (.fork (.fork (.fork (.leaf 14983 0) (.leaf 15013 3181)) (.fork (.leaf 15017 5097) (.leaf 15031 0))) (.fork (.fork (.leaf 15053 5799) (.leaf 15061 506)) (.fork (.leaf 15073 5336) (.leaf 15077 4009))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 15083 0) (.leaf 15091 0)) (.fork (.leaf 15101 1943) (.leaf 15107 0))) (.fork (.fork (.leaf 15121 5905) (.leaf 15131 0)) (.fork (.leaf 15137 2218) (.leaf 15139 0)))) (.fork (.fork (.fork (.leaf 15149 3466) (.leaf 15161 4482)) (.fork (.leaf 15173 5348) (.leaf 15187 0))) (.fork (.fork (.leaf 15193 5682) (.leaf 15199 0)) (.fork (.leaf 15217 629) (.leaf 15227 0)))))
    (.fork (.fork (.fork (.fork (.leaf 15233 7394) (.leaf 15241 3683)) (.fork (.leaf 15259 0) (.leaf 15263 0))) (.fork (.fork (.leaf 15269 7026) (.leaf 15271 0)) (.fork (.leaf 15277 618) (.leaf 15287 0)))) (.fork (.fork (.fork (.leaf 15289 4966) (.leaf 15299 0)) (.fork (.leaf 15307 0) (.leaf 15313 175))) (.fork (.fork (.leaf 15319 0) (.leaf 15329 5671)) (.fork (.leaf 15331 0) (.leaf 15349 3768)))))))) (.band 15359 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 15359 0) (.leaf 15361 3968)) (.fork (.leaf 15373 2811) (.leaf 15377 124))) (.fork (.fork (.leaf 15383 0) (.leaf 15391 0)) (.fork (.leaf 15401 3105) (.leaf 15413 6696)))) (.fork (.fork (.fork (.leaf 15427 0) (.leaf 15439 0)) (.fork (.leaf 15443 0) (.leaf 15451 0))) (.fork (.fork (.leaf 15461 4521) (.leaf 15467 0)) (.fork (.leaf 15473 6846) (.leaf 15493 7348)))))
    (.fork (.fork (.fork (.fork (.leaf 15497 5624) (.leaf 15511 0)) (.fork (.leaf 15527 0) (.leaf 15541 514))) (.fork (.fork (.leaf 15551 0) (.leaf 15559 0)) (.fork (.leaf 15569 7645) (.leaf 15581 5808)))) (.fork (.fork (.fork (.leaf 15583 0) (.leaf 15601 4152)) (.fork (.leaf 15607 0) (.leaf 15619 0))) (.fork (.fork (.leaf 15629 7752) (.leaf 15641 3879)) (.fork (.leaf 15643 0) (.leaf 15647 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 15649 2533) (.leaf 15661 2631)) (.fork (.leaf 15667 0) (.leaf 15671 0))) (.fork (.fork (.leaf 15679 0) (.leaf 15683 0)) (.fork (.leaf 15727 0) (.leaf 15731 0)))) (.fork (.fork (.fork (.leaf 15733 1079) (.leaf 15737 1650)) (.fork (.leaf 15739 0) (.leaf 15749 3648))) (.fork (.fork (.leaf 15761 397) (.leaf 15767 0)) (.fork (.leaf 15773 1470) (.leaf 15787 0)))))
    (.fork (.fork (.fork (.fork (.leaf 15791 0) (.leaf 15797 4178)) (.fork (.leaf 15803 0) (.leaf 15809 6520))) (.fork (.fork (.leaf 15817 7526) (.leaf 15823 0)) (.fork (.leaf 15859 0) (.leaf 15877 126)))) (.fork (.fork (.fork (.leaf 15881 4955) (.leaf 15887 0)) (.fork (.leaf 15889 735) (.leaf 15901 3155))) (.fork (.fork (.leaf 15907 0) (.leaf 15913 2846)) (.fork (.leaf 15919 0) (.leaf 15923 0)))))))))) (.fork (.fork (.band 15937 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 15937 4873) (.leaf 15959 0)) (.fork (.leaf 15971 0) (.leaf 15973 4844))) (.fork (.fork (.leaf 15991 0) (.leaf 16001 645)) (.fork (.leaf 16007 0) (.leaf 16033 6449)))) (.fork (.fork (.fork (.leaf 16057 3461) (.leaf 16061 3589)) (.fork (.leaf 16063 0) (.leaf 16067 0))) (.fork (.fork (.leaf 16069 1022) (.leaf 16073 1653)) (.fork (.leaf 16087 0) (.leaf 16091 0)))))
    (.fork (.fork (.fork (.fork (.leaf 16097 6222) (.leaf 16103 0)) (.fork (.leaf 16111 0) (.leaf 16127 0))) (.fork (.fork (.leaf 16139 0) (.leaf 16141 6877)) (.fork (.leaf 16183 0) (.leaf 16187 0)))) (.fork (.fork (.fork (.leaf 16189 969) (.leaf 16193 2040)) (.fork (.leaf 16217 6147) (.leaf 16223 0))) (.fork (.fork (.leaf 16229 4856) (.leaf 16231 0)) (.fork (.leaf 16249 7177) (.leaf 16253 4396))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 16267 0) (.leaf 16273 6791)) (.fork (.leaf 16301 3130) (.leaf 16319 0))) (.fork (.fork (.leaf 16333 7847) (.leaf 16339 0)) (.fork (.leaf 16349 3972) (.leaf 16361 5549)))) (.fork (.fork (.fork (.leaf 16363 0) (.leaf 16369 4636)) (.fork (.leaf 16381 181) (.leaf 16411 0))) (.fork (.fork (.leaf 16417 3846) (.leaf 16421 3629)) (.fork (.leaf 16427 0) (.leaf 16433 7061)))))
    (.fork (.fork (.fork (.fork (.leaf 16447 0) (.leaf 16451 0)) (.fork (.leaf 16453 907) (.leaf 16477 4191))) (.fork (.fork (.leaf 16481 2699) (.leaf 16487 0)) (.fork (.leaf 16493 2187) (.leaf 16519 0)))) (.fork (.fork (.fork (.leaf 16529 2473) (.leaf 16547 0)) (.fork (.leaf 16553 7630) (.leaf 16561 3477))) (.fork (.fork (.leaf 16567 0) (.leaf 16573 7411)) (.fork (.leaf 16603 0) (.leaf 16607 0)))))))) (.band 16619 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 16619 0) (.leaf 16631 0)) (.fork (.leaf 16633 8084) (.leaf 16649 5727))) (.fork (.fork (.leaf 16651 0) (.leaf 16657 4132)) (.fork (.leaf 16661 7000) (.leaf 16673 1954)))) (.fork (.fork (.fork (.leaf 16691 0) (.leaf 16693 5349)) (.fork (.leaf 16699 0) (.leaf 16703 0))) (.fork (.fork (.leaf 16729 5440) (.leaf 16741 1687)) (.fork (.leaf 16747 0) (.leaf 16759 0)))))
    (.fork (.fork (.fork (.fork (.leaf 16763 0) (.leaf 16787 0)) (.fork (.leaf 16811 0) (.leaf 16823 0))) (.fork (.fork (.leaf 16829 2575) (.leaf 16831 0)) (.fork (.leaf 16843 0) (.leaf 16871 0)))) (.fork (.fork (.fork (.leaf 16879 0) (.leaf 16883 0)) (.fork (.leaf 16889 7937) (.leaf 16901 130))) (.fork (.fork (.leaf 16903 0) (.leaf 16921 7987)) (.fork (.leaf 16927 0) (.leaf 16931 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 16937 8323) (.leaf 16943 0)) (.fork (.leaf 16963 0) (.leaf 16979 0))) (.fork (.fork (.leaf 16981 3788) (.leaf 16987 0)) (.fork (.leaf 16993 5821) (.leaf 17011 0)))) (.fork (.fork (.fork (.leaf 17021 7725) (.leaf 17027 0)) (.fork (.leaf 17029 7375) (.leaf 17033 761))) (.fork (.fork (.leaf 17041 7662) (.leaf 17047 0)) (.fork (.leaf 17053 292) (.leaf 17077 1579)))))
    (.fork (.fork (.fork (.fork (.leaf 17093 1821) (.leaf 17099 0)) (.fork (.leaf 17107 0) (.leaf 17117 5644))) (.fork (.fork (.leaf 17123 0) (.leaf 17137 7318)) (.fork (.leaf 17159 0) (.leaf 17167 0)))) (.fork (.fork (.fork (.leaf 17183 0) (.leaf 17189 3041)) (.fork (.leaf 17191 0) (.leaf 17203 0))) (.fork (.fork (.leaf 17207 0) (.leaf 17209 6167)) (.fork (.leaf 17231 0) (.leaf 17239 0))))))))) (.fork (.band 17257 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 17257 1026) (.leaf 17291 0)) (.fork (.leaf 17293 7291) (.leaf 17299 0))) (.fork (.fork (.leaf 17317 671) (.leaf 17321 1355)) (.fork (.leaf 17327 0) (.leaf 17333 8245)))) (.fork (.fork (.fork (.leaf 17341 4135) (.leaf 17351 0)) (.fork (.leaf 17359 0) (.leaf 17377 1503))) (.fork (.fork (.leaf 17383 0) (.leaf 17387 0)) (.fork (.leaf 17389 417) (.leaf 17393 769)))))
    (.fork (.fork (.fork (.fork (.leaf 17401 1544) (.leaf 17417 5451)) (.fork (.leaf 17419 0) (.leaf 17431 0))) (.fork (.fork (.leaf 17443 0) (.leaf 17449 7006)) (.fork (.leaf 17467 0) (.leaf 17471 0)))) (.fork (.fork (.fork (.leaf 17477 8408) (.leaf 17483 0)) (.fork (.leaf 17489 5892) (.leaf 17491 0))) (.fork (.fork (.leaf 17497 3462) (.leaf 17509 2528)) (.fork (.leaf 17519 0) (.leaf 17539 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 17551 0) (.leaf 17569 4040)) (.fork (.leaf 17573 1384) (.leaf 17579 0))) (.fork (.fork (.leaf 17581 8256) (.leaf 17597 4705)) (.fork (.leaf 17599 0) (.leaf 17609 1513)))) (.fork (.fork (.fork (.leaf 17623 0) (.leaf 17627 0)) (.fork (.leaf 17657 5345) (.leaf 17659 0))) (.fork (.fork (.leaf 17669 3283) (.leaf 17681 3810)) (.fork (.leaf 17683 0) (.leaf 17707 0)))))
    (.fork (.fork (.fork (.fork (.leaf 17713 4160) (.leaf 17729 7538)) (.fork (.leaf 17737 8124) (.leaf 17747 0))) (.fork (.fork (.leaf 17749 5410) (.leaf 17761 298)) (.fork (.leaf 17783 0) (.leaf 17789 5350)))) (.fork (.fork (.fork (.leaf 17791 0) (.leaf 17807 0)) (.fork (.leaf 17827 0) (.leaf 17837 681))) (.fork (.fork (.leaf 17839 0) (.leaf 17851 0)) (.fork (.leaf 17863 0) (.leaf 17881 8791)))))))) (.fork (.band 17891 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 17891 0) (.leaf 17903 0)) (.fork (.leaf 17909 7487) (.leaf 17911 0))) (.fork (.fork (.leaf 17921 1612) (.leaf 17923 0)) (.fork (.leaf 17929 1865) (.leaf 17939 0)))) (.fork (.fork (.fork (.leaf 17957 134) (.leaf 17959 0)) (.fork (.leaf 17971 0) (.leaf 17977 2465))) (.fork (.fork (.leaf 17981 3623) (.leaf 17987 0)) (.fork (.leaf 17989 8718) (.leaf 18013 5011)))))
    (.fork (.fork (.fork (.fork (.leaf 18041 1909) (.leaf 18043 0)) (.fork (.leaf 18047 0) (.leaf 18049 5059))) (.fork (.fork (.leaf 18059 0) (.leaf 18061 6618)) (.fork (.leaf 18077 8229) (.leaf 18089 2720)))) (.fork (.fork (.fork (.leaf 18097 3097) (.leaf 18119 0)) (.fork (.leaf 18121 8910) (.leaf 18127 0))) (.fork (.fork (.leaf 18131 0) (.leaf 18133 2229)) (.fork (.leaf 18143 0) (.leaf 18149 7537))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 18169 486) (.leaf 18181 1221)) (.fork (.leaf 18191 0) (.leaf 18199 0))) (.fork (.fork (.leaf 18211 0) (.leaf 18217 5810)) (.fork (.leaf 18223 0) (.leaf 18229 9047)))) (.fork (.fork (.fork (.leaf 18233 427) (.leaf 18251 0)) (.fork (.leaf 18253 7263) (.leaf 18257 1995))) (.fork (.fork (.leaf 18269 984) (.leaf 18287 0)) (.fork (.leaf 18289 2303) (.leaf 18301 8336)))))
    (.fork (.fork (.fork (.fork (.leaf 18307 0) (.leaf 18311 0)) (.fork (.leaf 18313 6731) (.leaf 18329 1760))) (.fork (.fork (.leaf 18341 6502) (.leaf 18353 8552)) (.fork (.leaf 18367 0) (.leaf 18371 0)))) (.fork (.fork (.fork (.leaf 18379 0) (.leaf 18397 7002)) (.fork (.leaf 18401 1336) (.leaf 18413 5773))) (.fork (.fork (.leaf 18427 0) (.leaf 18433 6531)) (.fork (.leaf 18439 0) (.leaf 18443 0)))))))) (.band 18451 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 18451 0) (.leaf 18457 5636)) (.fork (.leaf 18461 870) (.leaf 18481 8077))) (.fork (.fork (.leaf 18493 7969) (.leaf 18503 0)) (.fork (.leaf 18517 1401) (.leaf 18521 3677)))) (.fork (.fork (.fork (.leaf 18523 0) (.leaf 18539 0)) (.fork (.leaf 18541 6526) (.leaf 18553 2234))) (.fork (.fork (.leaf 18583 0) (.leaf 18587 0)) (.fork (.leaf 18593 7118) (.leaf 18617 5065)))))
    (.fork (.fork (.fork (.fork (.leaf 18637 3766) (.leaf 18661 3224)) (.fork (.leaf 18671 0) (.leaf 18679 0))) (.fork (.fork (.leaf 18691 0) (.leaf 18701 2276)) (.fork (.leaf 18713 7598) (.leaf 18719 0)))) (.fork (.fork (.fork (.leaf 18731 0) (.leaf 18743 0)) (.fork (.leaf 18749 433) (.leaf 18757 2036))) (.fork (.fork (.leaf 18773 9318) (.leaf 18787 0)) (.fork (.leaf 18793 3559) (.leaf 18797 5190))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 18803 0) (.leaf 18839 0)) (.fork (.leaf 18859 0) (.leaf 18869 5647))) (.fork (.fork (.leaf 18899 0) (.leaf 18911 0)) (.fork (.leaf 18913 7869) (.leaf 18917 1835)))) (.fork (.fork (.fork (.leaf 18919 0) (.leaf 18947 0)) (.fork (.leaf 18959 0) (.leaf 18973 308))) (.fork (.fork (.leaf 18979 0) (.leaf 19001 9252)) (.fork (.leaf 19009 7463) (.leaf 19013 195)))))
    (.fork (.fork (.fork (.fork (.leaf 19031 0) (.leaf 19037 5467)) (.fork (.leaf 19051 0) (.leaf 19069 7600))) (.fork (.fork (.leaf 19073 5184) (.leaf 19079 0)) (.fork (.leaf 19081 2797) (.leaf 19087 0)))) (.fork (.fork (.fork (.leaf 19121 6889) (.leaf 19139 0)) (.fork (.leaf 19141 7271) (.leaf 19157 4519))) (.fork (.fork (.leaf 19163 0) (.leaf 19181 3292)) (.fork (.leaf 19183 0) (.leaf 19207 0))))))))))))))
    (.fork (.fork (.fork (.fork (.fork (.band 19211 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 19211 0) (.leaf 19213 7379)) (.fork (.leaf 19219 0) (.leaf 19231 0))) (.fork (.fork (.leaf 19237 2193) (.leaf 19249 5418)) (.fork (.leaf 19259 0) (.leaf 19267 0)))) (.fork (.fork (.fork (.leaf 19273 6278) (.leaf 19289 1450)) (.fork (.leaf 19301 9057) (.leaf 19309 4702))) (.fork (.fork (.leaf 19319 0) (.leaf 19333 9106)) (.fork (.leaf 19373 8098) (.leaf 19379 0)))))
    (.fork (.fork (.fork (.fork (.leaf 19381 574) (.leaf 19387 0)) (.fork (.leaf 19391 0) (.leaf 19403 0))) (.fork (.fork (.leaf 19417 3844) (.leaf 19421 1956)) (.fork (.leaf 19423 0) (.leaf 19427 0)))) (.fork (.fork (.fork (.leaf 19429 5523) (.leaf 19433 4684)) (.fork (.leaf 19441 7939) (.leaf 19447 0))) (.fork (.fork (.leaf 19457 8155) (.leaf 19463 0)) (.fork (.leaf 19469 312) (.leaf 19471 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 19477 7994) (.leaf 19483 0)) (.fork (.leaf 19489 1484) (.leaf 19501 7650))) (.fork (.fork (.leaf 19507 0) (.leaf 19531 0)) (.fork (.leaf 19541 3069) (.leaf 19543 0)))) (.fork (.fork (.fork (.leaf 19553 6280) (.leaf 19559 0)) (.fork (.leaf 19571 0) (.leaf 19577 3662))) (.fork (.fork (.leaf 19583 0) (.leaf 19597 4821)) (.fork (.leaf 19603 0) (.leaf 19609 6583)))))
    (.fork (.fork (.fork (.fork (.leaf 19661 8255) (.leaf 19681 4358)) (.fork (.leaf 19687 0) (.leaf 19697 7980))) (.fork (.fork (.leaf 19699 0) (.leaf 19709 4093)) (.fork (.leaf 19717 7106) (.leaf 19727 0)))) (.fork (.fork (.fork (.leaf 19739 0) (.leaf 19751 0)) (.fork (.leaf 19753 6102) (.leaf 19759 0))) (.fork (.fork (.leaf 19763 0) (.leaf 19777 8125)) (.fork (.leaf 19793 4334) (.leaf 19801 199)))))))) (.band 19813 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 19813 7965) (.leaf 19819 0)) (.fork (.leaf 19841 4387) (.leaf 19843 0))) (.fork (.fork (.leaf 19853 3869) (.leaf 19861 3593)) (.fork (.leaf 19867 0) (.leaf 19889 4688)))) (.fork (.fork (.fork (.leaf 19891 0) (.leaf 19913 9306)) (.fork (.leaf 19919 0) (.leaf 19927 0))) (.fork (.fork (.leaf 19937 6032) (.leaf 19949 1215)) (.fork (.leaf 19961 8412) (.leaf 19963 0)))))
    (.fork (.fork (.fork (.fork (.leaf 19973 6763) (.leaf 19979 0)) (.fork (.leaf 19991 0) (.leaf 19993 5412))) (.fork (.fork (.leaf 19997 2302) (.leaf 20011 0)) (.fork (.leaf 20021 3823) (.leaf 20023 0)))) (.fork (.fork (.fork (.leaf 20029 9444) (.leaf 20047 0)) (.fork (.leaf 20051 0) (.leaf 20063 0))) (.fork (.fork (.leaf 20071 0) (.leaf 20089 3263)) (.fork (.leaf 20101 4946) (.leaf 20107 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 20113 1617) (.leaf 20117 2992)) (.fork (.leaf 20123 0) (.leaf 20129 9633))) (.fork (.fork (.leaf 20143 0) (.leaf 20147 0)) (.fork (.leaf 20149 8835) (.leaf 20161 6870)))) (.fork (.fork (.fork (.leaf 20173 6677) (.leaf 20177 9347)) (.fork (.leaf 20183 0) (.leaf 20201 201))) (.fork (.fork (.leaf 20219 0) (.leaf 20231 0)) (.fork (.leaf 20233 766) (.leaf 20249 9233)))))
    (.fork (.fork (.fork (.fork (.leaf 20261 5544) (.leaf 20269 9841)) (.fork (.leaf 20287 0) (.leaf 20297 1085))) (.fork (.fork (.leaf 20323 0) (.leaf 20327 0)) (.fork (.leaf 20333 1575) (.leaf 20341 6630)))) (.fork (.fork (.fork (.leaf 20347 0) (.leaf 20353 10017)) (.fork (.leaf 20357 6229) (.leaf 20359 0))) (.fork (.fork (.leaf 20369 3568) (.leaf 20389 2728)) (.fork (.leaf 20393 3527) (.leaf 20399 0))))))))) (.fork (.band 20407 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 20407 0) (.leaf 20411 0)) (.fork (.leaf 20431 0) (.leaf 20441 4234))) (.fork (.fork (.leaf 20443 0) (.leaf 20477 6629)) (.fork (.leaf 20479 0) (.leaf 20483 0)))) (.fork (.fork (.fork (.leaf 20507 0) (.leaf 20509 2186)) (.fork (.leaf 20521 453) (.leaf 20533 9292))) (.fork (.fork (.leaf 20543 0) (.leaf 20549 6179)) (.fork (.leaf 20551 0) (.leaf 20563 0)))))
    (.fork (.fork (.fork (.fork (.leaf 20593 1728) (.leaf 20599 0)) (.fork (.leaf 20611 0) (.leaf 20627 0))) (.fork (.fork (.leaf 20639 0) (.leaf 20641 7053)) (.fork (.leaf 20663 0) (.leaf 20681 2675)))) (.fork (.fork (.fork (.leaf 20693 5392) (.leaf 20707 0)) (.fork (.leaf 20717 5511) (.leaf 20719 0))) (.fork (.fork (.leaf 20731 0) (.leaf 20743 0)) (.fork (.leaf 20747 0) (.leaf 20749 2453))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 20753 4576) (.leaf 20759 0)) (.fork (.leaf 20771 0) (.leaf 20773 1162))) (.fork (.fork (.leaf 20789 2489) (.leaf 20807 0)) (.fork (.leaf 20809 5493) (.leaf 20849 7290)))) (.fork (.fork (.fork (.leaf 20857 1883) (.leaf 20873 3425)) (.fork (.leaf 20879 0) (.leaf 20887 0))) (.fork (.fork (.leaf 20897 3841) (.leaf 20899 0)) (.fork (.leaf 20903 0) (.leaf 20921 9934)))))
    (.fork (.fork (.fork (.fork (.leaf 20929 2015) (.leaf 20939 0)) (.fork (.leaf 20947 0) (.leaf 20959 0))) (.fork (.fork (.leaf 20963 0) (.leaf 20981 6106)) (.fork (.leaf 20983 0) (.leaf 21001 7282)))) (.fork (.fork (.fork (.leaf 21011 0) (.leaf 21013 205)) (.fork (.leaf 21017 7074) (.leaf 21019 0))) (.fork (.fork (.leaf 21023 0) (.leaf 21031 0)) (.fork (.leaf 21059 0) (.leaf 21061 3486)))))))) (.band 21067 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 21067 0) (.leaf 21089 2618)) (.fork (.leaf 21101 8271) (.leaf 21107 0))) (.fork (.fork (.leaf 21121 9203) (.leaf 21139 0)) (.fork (.leaf 21143 0) (.leaf 21149 4480)))) (.fork (.fork (.fork (.leaf 21157 2477) (.leaf 21163 0)) (.fork (.leaf 21169 1752) (.leaf 21179 0))) (.fork (.fork (.leaf 21187 0) (.leaf 21191 0)) (.fork (.leaf 21193 10028) (.leaf 21211 0)))))
    (.fork (.fork (.fork (.fork (.leaf 21221 4537) (.leaf 21227 0)) (.fork (.leaf 21247 0) (.leaf 21269 9781))) (.fork (.fork (.leaf 21277 934) (.leaf 21283 0)) (.fork (.leaf 21313 5034) (.leaf 21317 146)))) (.fork (.fork (.fork (.leaf 21319 0) (.leaf 21323 0)) (.fork (.leaf 21341 4239) (.leaf 21347 0))) (.fork (.fork (.leaf 21377 7925) (.leaf 21379 0)) (.fork (.leaf 21383 0) (.leaf 21391 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 21397 9526) (.leaf 21401 8731)) (.fork (.leaf 21407 0) (.leaf 21419 0))) (.fork (.fork (.leaf 21433 732) (.leaf 21467 0)) (.fork (.leaf 21481 10207) (.leaf 21487 0)))) (.fork (.fork (.fork (.leaf 21491 0) (.leaf 21493 3460)) (.fork (.leaf 21499 0) (.leaf 21503 0))) (.fork (.fork (.leaf 21517 328) (.leaf 21521 7437)) (.fork (.leaf 21523 0) (.leaf 21529 3500)))))
    (.fork (.fork (.fork (.fork (.leaf 21557 3260) (.leaf 21559 0)) (.fork (.leaf 21563 0) (.leaf 21569 6356))) (.fork (.fork (.leaf 21577 749) (.leaf 21587 0)) (.fork (.leaf 21589 1119) (.leaf 21599 0)))) (.fork (.fork (.fork (.leaf 21601 894) (.leaf 21611 0)) (.fork (.leaf 21613 10733) (.leaf 21617 1917))) (.fork (.fork (.leaf 21647 0) (.leaf 21649 10660)) (.fork (.leaf 21661 8164) (.leaf 21673 8109)))))))))) (.fork (.fork (.band 21683 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 21683 0) (.leaf 21701 5837)) (.fork (.leaf 21713 1188) (.leaf 21727 0))) (.fork (.fork (.leaf 21737 9556) (.leaf 21739 0)) (.fork (.leaf 21751 0) (.leaf 21757 1043)))) (.fork (.fork (.fork (.leaf 21767 0) (.leaf 21773 4461)) (.fork (.leaf 21787 0) (.leaf 21799 0))) (.fork (.fork (.leaf 21803 0) (.leaf 21817 2476)) (.fork (.leaf 21821 3925) (.leaf 21839 0)))))
    (.fork (.fork (.fork (.fork (.leaf 21841 209) (.leaf 21851 0)) (.fork (.leaf 21859 0) (.leaf 21863 0))) (.fork (.fork (.leaf 21871 0) (.leaf 21881 2408)) (.fork (.leaf 21893 9798) (.leaf 21911 0)))) (.fork (.fork (.fork (.leaf 21929 8742) (.leaf 21937 8668)) (.fork (.leaf 21943 0) (.leaf 21961 5643))) (.fork (.fork (.leaf 21977 8565) (.leaf 21991 0)) (.fork (.leaf 21997 7176) (.leaf 22003 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 22013 5116) (.leaf 22027 0)) (.fork (.leaf 22031 0) (.leaf 22037 6920))) (.fork (.fork (.leaf 22039 0) (.leaf 22051 0)) (.fork (.leaf 22063 0) (.leaf 22067 0)))) (.fork (.fork (.fork (.leaf 22073 8501) (.leaf 22079 0)) (.fork (.leaf 22091 0) (.leaf 22093 3006))) (.fork (.fork (.leaf 22109 5981) (.leaf 22111 0)) (.fork (.leaf 22123 0) (.leaf 22129 10317)))))
    (.fork (.fork (.fork (.fork (.leaf 22133 4200) (.leaf 22147 0)) (.fork (.leaf 22153 2650) (.leaf 22157 759))) (.fork (.fork (.leaf 22159 0) (.leaf 22171 0)) (.fork (.leaf 22189 6407) (.leaf 22193 9147)))) (.fork (.fork (.fork (.leaf 22229 9746) (.leaf 22247 0)) (.fork (.leaf 22259 0) (.leaf 22271 0))) (.fork (.fork (.leaf 22273 8867) (.leaf 22277 5035)) (.fork (.leaf 22279 0) (.leaf 22283 0)))))))) (.band 22291 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 22291 0) (.leaf 22303 0)) (.fork (.leaf 22307 0) (.leaf 22343 0))) (.fork (.fork (.leaf 22349 5722) (.leaf 22367 0)) (.fork (.leaf 22369 2612) (.leaf 22381 4921)))) (.fork (.fork (.fork (.leaf 22391 0) (.leaf 22397 4810)) (.fork (.leaf 22409 5922) (.leaf 22433 6821))) (.fork (.fork (.leaf 22441 1170) (.leaf 22447 0)) (.fork (.leaf 22453 1289) (.leaf 22469 6508)))))
    (.fork (.fork (.fork (.fork (.leaf 22481 2131) (.leaf 22483 0)) (.fork (.leaf 22501 150) (.leaf 22511 0))) (.fork (.fork (.leaf 22531 0) (.leaf 22541 3860)) (.fork (.leaf 22543 0) (.leaf 22549 6464)))) (.fork (.fork (.fork (.leaf 22567 0) (.leaf 22571 0)) (.fork (.leaf 22573 6312) (.leaf 22613 6932))) (.fork (.fork (.leaf 22619 0) (.leaf 22621 6183)) (.fork (.leaf 22637 3975) (.leaf 22639 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 22643 0) (.leaf 22651 0)) (.fork (.leaf 22669 3476) (.leaf 22679 0))) (.fork (.fork (.leaf 22691 0) (.leaf 22697 4582)) (.fork (.leaf 22699 0) (.leaf 22709 9702)))) (.fork (.fork (.fork (.leaf 22717 5595) (.leaf 22721 3843)) (.fork (.leaf 22727 0) (.leaf 22739 0))) (.fork (.fork (.leaf 22741 7329) (.leaf 22751 0)) (.fork (.leaf 22769 5238) (.leaf 22777 4739)))))
    (.fork (.fork (.fork (.fork (.leaf 22783 0) (.leaf 22787 0)) (.fork (.leaf 22807 0) (.leaf 22811 0))) (.fork (.fork (.leaf 22817 5742) (.leaf 22853 8638)) (.fork (.leaf 22859 0) (.leaf 22861 10821)))) (.fork (.fork (.fork (.leaf 22871 0) (.leaf 22877 9673)) (.fork (.leaf 22901 2275) (.leaf 22907 0))) (.fork (.fork (.leaf 22921 7256) (.leaf 22937 8754)) (.fork (.leaf 22943 0) (.leaf 22961 8868))))))))) (.fork (.band 22963 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 22963 0) (.leaf 22973 10839)) (.fork (.leaf 22993 1398) (.leaf 23003 0))) (.fork (.fork (.leaf 23011 0) (.leaf 23017 11100)) (.fork (.leaf 23021 2946) (.leaf 23027 0)))) (.fork (.fork (.fork (.leaf 23029 1996) (.leaf 23039 0)) (.fork (.leaf 23041 8930) (.leaf 23053 9096))) (.fork (.fork (.leaf 23057 10078) (.leaf 23059 0)) (.fork (.leaf 23063 0) (.leaf 23071 0)))))
    (.fork (.fork (.fork (.fork (.leaf 23081 3132) (.leaf 23087 0)) (.fork (.leaf 23099 0) (.leaf 23117 7634))) (.fork (.fork (.leaf 23131 0) (.leaf 23143 0)) (.fork (.leaf 23159 0) (.leaf 23167 0)))) (.fork (.fork (.fork (.leaf 23173 8407) (.leaf 23189 5062)) (.fork (.leaf 23197 7121) (.leaf 23201 10448))) (.fork (.fork (.leaf 23203 0) (.leaf 23209 1737)) (.fork (.leaf 23227 0) (.leaf 23251 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 23269 2866) (.leaf 23279 0)) (.fork (.leaf 23291 0) (.leaf 23293 7367))) (.fork (.fork (.leaf 23297 7328) (.leaf 23311 0)) (.fork (.leaf 23321 6497) (.leaf 23327 0)))) (.fork (.fork (.fork (.leaf 23333 8899) (.leaf 23339 0)) (.fork (.leaf 23357 8935) (.leaf 23369 5047))) (.fork (.fork (.leaf 23371 0) (.leaf 23399 0)) (.fork (.leaf 23417 10613) (.leaf 23431 0)))))
    (.fork (.fork (.fork (.fork (.leaf 23447 0) (.leaf 23459 0)) (.fork (.leaf 23473 2915) (.leaf 23497 4573))) (.fork (.fork (.leaf 23509 7068) (.leaf 23531 0)) (.fork (.leaf 23537 3980) (.leaf 23539 0)))) (.fork (.fork (.fork (.leaf 23549 7922) (.leaf 23557 4668)) (.fork (.leaf 23561 3238) (.leaf 23563 0))) (.fork (.fork (.leaf 23567 0) (.leaf 23581 4400)) (.fork (.leaf 23593 768) (.leaf 23599 0)))))))) (.band 23603 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 23603 0) (.leaf 23609 554)) (.fork (.leaf 23623 0) (.leaf 23627 0))) (.fork (.fork (.leaf 23629 10889) (.leaf 23633 5131)) (.fork (.leaf 23663 0) (.leaf 23669 7775)))) (.fork (.fork (.fork (.leaf 23671 0) (.leaf 23677 6814)) (.fork (.leaf 23687 0) (.leaf 23689 11135))) (.fork (.fork (.leaf 23719 0) (.leaf 23741 4779)) (.fork (.leaf 23743 0) (.leaf 23747 0)))))
    (.fork (.fork (.fork (.fork (.leaf 23753 4975) (.leaf 23761 9075)) (.fork (.leaf 23767 0) (.leaf 23773 5183))) (.fork (.fork (.leaf 23789 8600) (.leaf 23801 6549)) (.fork (.leaf 23813 6161) (.leaf 23819 0)))) (.fork (.fork (.fork (.leaf 23827 0) (.leaf 23831 0)) (.fork (.leaf 23833 7056) (.leaf 23857 5717))) (.fork (.fork (.leaf 23869 11616) (.leaf 23873 2443)) (.fork (.leaf 23879 0) (.leaf 23887 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 23893 1093) (.leaf 23899 0)) (.fork (.leaf 23909 1763) (.leaf 23911 0))) (.fork (.fork (.leaf 23917 10320) (.leaf 23929 3719)) (.fork (.leaf 23957 6346) (.leaf 23971 0)))) (.fork (.fork (.fork (.leaf 23977 1871) (.leaf 23981 219)) (.fork (.leaf 23993 9641) (.leaf 24001 2844))) (.fork (.fork (.leaf 24007 0) (.leaf 24019 0)) (.fork (.leaf 24023 0) (.leaf 24029 11937)))))
    (.fork (.fork (.fork (.fork (.leaf 24043 0) (.leaf 24049 5213)) (.fork (.leaf 24061 4036) (.leaf 24071 0))) (.fork (.fork (.leaf 24077 11413) (.leaf 24083 0)) (.fork (.leaf 24091 0) (.leaf 24097 3351)))) (.fork (.fork (.fork (.leaf 24103 0) (.leaf 24107 0)) (.fork (.leaf 24109 8200) (.leaf 24113 10264))) (.fork (.fork (.leaf 24121 5144) (.leaf 24133 1530)) (.fork (.leaf 24137 7128) (.leaf 24151 0)))))))))))
    (.fork (.fork (.fork (.band 24169 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 24169 2027) (.leaf 24179 0)) (.fork (.leaf 24181 1773) (.leaf 24197 7043))) (.fork (.fork (.leaf 24203 0) (.leaf 24223 0)) (.fork (.leaf 24229 4578) (.leaf 24239 0)))) (.fork (.fork (.fork (.leaf 24247 0) (.leaf 24251 0)) (.fork (.leaf 24281 4543) (.leaf 24317 11098))) (.fork (.fork (.leaf 24329 2081) (.leaf 24337 156)) (.fork (.leaf 24359 0) (.leaf 24371 0)))))
    (.fork (.fork (.fork (.fork (.leaf 24373 3003) (.leaf 24379 0)) (.fork (.leaf 24391 0) (.leaf 24407 0))) (.fork (.fork (.leaf 24413 11014) (.leaf 24419 0)) (.fork (.leaf 24421 221) (.leaf 24439 0)))) (.fork (.fork (.fork (.leaf 24443 0) (.leaf 24469 564)) (.fork (.leaf 24473 5957) (.leaf 24481 4431))) (.fork (.fork (.leaf 24499 0) (.leaf 24509 1107)) (.fork (.leaf 24517 7868) (.leaf 24527 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 24533 11434) (.leaf 24547 0)) (.fork (.leaf 24551 0) (.leaf 24571 0))) (.fork (.fork (.leaf 24593 5615) (.leaf 24611 0)) (.fork (.leaf 24623 0) (.leaf 24631 0)))) (.fork (.fork (.fork (.leaf 24659 0) (.leaf 24671 0)) (.fork (.leaf 24677 801) (.leaf 24683 0))) (.fork (.fork (.leaf 24691 0) (.leaf 24697 6491)) (.fork (.leaf 24709 11037) (.leaf 24733 11863)))))
    (.fork (.fork (.fork (.fork (.leaf 24749 7409) (.leaf 24763 0)) (.fork (.leaf 24767 0) (.leaf 24781 352))) (.fork (.fork (.leaf 24793 2053) (.leaf 24799 0)) (.fork (.leaf 24809 11524) (.leaf 24821 3627)))) (.fork (.fork (.fork (.leaf 24841 11128) (.leaf 24847 0)) (.fork (.leaf 24851 0) (.leaf 24859 0))) (.fork (.fork (.leaf 24877 5020) (.leaf 24889 7143)) (.fork (.leaf 24907 0) (.leaf 24917 3795)))))))) (.band 24919 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 24919 0) (.leaf 24923 0)) (.fork (.leaf 24943 0) (.leaf 24953 8701))) (.fork (.fork (.leaf 24967 0) (.leaf 24971 0)) (.fork (.leaf 24977 1680) (.leaf 24979 0)))) (.fork (.fork (.fork (.leaf 24989 9964) (.leaf 25013 7124)) (.fork (.leaf 25031 0) (.leaf 25033 2152))) (.fork (.fork (.leaf 25037 11490) (.leaf 25057 8660)) (.fork (.leaf 25073 10695) (.leaf 25087 0)))))
    (.fork (.fork (.fork (.fork (.leaf 25097 11556) (.leaf 25111 0)) (.fork (.leaf 25117 11631) (.leaf 25121 5890))) (.fork (.fork (.leaf 25127 0) (.leaf 25147 0)) (.fork (.leaf 25153 2209) (.leaf 25163 0)))) (.fork (.fork (.fork (.leaf 25169 2204) (.leaf 25171 0)) (.fork (.leaf 25183 0) (.leaf 25189 3348))) (.fork (.fork (.leaf 25219 0) (.leaf 25229 7467)) (.fork (.leaf 25237 12291) (.leaf 25243 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 25247 0) (.leaf 25253 10389)) (.fork (.leaf 25261 3086) (.leaf 25301 503))) (.fork (.fork (.leaf 25303 0) (.leaf 25307 0)) (.fork (.leaf 25309 2868) (.leaf 25321 9148)))) (.fork (.fork (.fork (.leaf 25339 0) (.leaf 25343 0)) (.fork (.leaf 25349 8331) (.leaf 25357 7194))) (.fork (.fork (.leaf 25367 0) (.leaf 25373 9247)) (.fork (.leaf 25391 0) (.leaf 25409 6153)))))
    (.fork (.fork (.fork (.fork (.leaf 25411 0) (.leaf 25423 0)) (.fork (.leaf 25439 0) (.leaf 25447 0))) (.fork (.fork (.leaf 25453 11082) (.leaf 25457 11993)) (.fork (.leaf 25463 0) (.leaf 25469 8709)))) (.fork (.fork (.fork (.leaf 25471 0) (.leaf 25523 0)) (.fork (.leaf 25537 1606) (.leaf 25541 1574))) (.fork (.fork (.leaf 25561 8029) (.leaf 25577 5570)) (.fork (.leaf 25579 0) (.leaf 25583 0))))))))) (.fork (.band 25589 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 25589 3077) (.leaf 25601 160)) (.fork (.leaf 25603 0) (.leaf 25609 8483))) (.fork (.fork (.leaf 25621 2087) (.leaf 25633 358)) (.fork (.leaf 25639 0) (.leaf 25643 0)))) (.fork (.fork (.fork (.leaf 25657 2365) (.leaf 25667 0)) (.fork (.leaf 25673 8830) (.leaf 25679 0))) (.fork (.fork (.leaf 25693 6667) (.leaf 25703 0)) (.fork (.leaf 25717 2384) (.leaf 25733 7091)))))
    (.fork (.fork (.fork (.fork (.leaf 25741 10865) (.leaf 25747 0)) (.fork (.leaf 25759 0) (.leaf 25763 0))) (.fork (.fork (.leaf 25771 0) (.leaf 25793 6649)) (.fork (.leaf 25799 0) (.leaf 25801 12468)))) (.fork (.fork (.fork (.leaf 25819 0) (.leaf 25841 7198)) (.fork (.leaf 25847 0) (.leaf 25849 7971))) (.fork (.fork (.leaf 25867 0) (.leaf 25873 8216)) (.fork (.leaf 25889 7605) (.leaf 25903 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 25913 7331) (.leaf 25919 0)) (.fork (.leaf 25931 0) (.leaf 25933 939))) (.fork (.fork (.leaf 25939 0) (.leaf 25943 0)) (.fork (.leaf 25951 0) (.leaf 25969 4425)))) (.fork (.fork (.fork (.leaf 25981 10566) (.leaf 25997 9128)) (.fork (.leaf 25999 0) (.leaf 26003 0))) (.fork (.fork (.leaf 26017 3169) (.leaf 26021 2586)) (.fork (.leaf 26029 7912) (.leaf 26041 9928)))))
    (.fork (.fork (.fork (.fork (.leaf 26053 11048) (.leaf 26083 0)) (.fork (.leaf 26099 0) (.leaf 26107 0))) (.fork (.fork (.leaf 26111 0) (.leaf 26113 8534)) (.fork (.leaf 26119 0) (.leaf 26141 10794)))) (.fork (.fork (.fork (.leaf 26153 2557) (.leaf 26161 3551)) (.fork (.leaf 26171 0) (.leaf 26177 1626))) (.fork (.fork (.leaf 26183 0) (.leaf 26189 1492)) (.fork (.leaf 26203 0) (.leaf 26209 362)))))))) (.band 26227 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 26227 0) (.leaf 26237 10378)) (.fork (.leaf 26249 8527) (.leaf 26251 0))) (.fork (.fork (.leaf 26261 11697) (.leaf 26263 0)) (.fork (.leaf 26267 0) (.leaf 26293 3733)))) (.fork (.fork (.fork (.leaf 26297 1235) (.leaf 26309 12749)) (.fork (.leaf 26317 513) (.leaf 26321 1308))) (.fork (.fork (.leaf 26339 0) (.leaf 26347 0)) (.fork (.leaf 26357 6680) (.leaf 26371 0)))))
    (.fork (.fork (.fork (.fork (.leaf 26387 0) (.leaf 26393 9452)) (.fork (.leaf 26399 0) (.leaf 26407 0))) (.fork (.fork (.leaf 26417 10684) (.leaf 26423 0)) (.fork (.leaf 26431 0) (.leaf 26437 2328)))) (.fork (.fork (.fork (.leaf 26449 5010) (.leaf 26459 0)) (.fork (.leaf 26479 0) (.leaf 26489 5108))) (.fork (.fork (.leaf 26497 7735) (.leaf 26501 8955)) (.fork (.leaf 26513 2710) (.leaf 26539 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 26557 12476) (.leaf 26561 5146)) (.fork (.leaf 26573 13205) (.leaf 26591 0))) (.fork (.fork (.leaf 26597 5121) (.leaf 26627 0)) (.fork (.leaf 26633 9967) (.leaf 26641 8260)))) (.fork (.fork (.fork (.leaf 26647 0) (.leaf 26669 8017)) (.fork (.leaf 26681 231) (.leaf 26683 0))) (.fork (.fork (.leaf 26687 0) (.leaf 26693 10631)) (.fork (.leaf 26699 0) (.leaf 26701 4314)))))
    (.fork (.fork (.fork (.fork (.leaf 26711 0) (.leaf 26713 11144)) (.fork (.leaf 26717 4037) (.leaf 26723 0))) (.fork (.fork (.leaf 26729 517) (.leaf 26731 0)) (.fork (.leaf 26737 5999) (.leaf 26759 0)))) (.fork (.fork (.fork (.leaf 26777 590) (.leaf 26783 0)) (.fork (.leaf 26801 3881) (.leaf 26813 1867))) (.fork (.fork (.leaf 26821 9829) (.leaf 26833 9960)) (.fork (.leaf 26839 0) (.leaf 26849 11077)))))))))) (.fork (.fork (.band 26861 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 26861 9884) (.leaf 26863 0)) (.fork (.leaf 26879 0) (.leaf 26881 676))) (.fork (.fork (.leaf 26891 0) (.leaf 26893 1485)) (.fork (.leaf 26903 0) (.leaf 26921 5417)))) (.fork (.fork (.fork (.leaf 26927 0) (.leaf 26947 0)) (.fork (.leaf 26951 0) (.leaf 26953 6180))) (.fork (.fork (.leaf 26959 0) (.leaf 26981 11075)) (.fork (.leaf 26987 0) (.leaf 26993 8647)))))
    (.fork (.fork (.fork (.fork (.leaf 27011 0) (.leaf 27017 2471)) (.fork (.leaf 27031 0) (.leaf 27043 0))) (.fork (.fork (.leaf 27059 0) (.leaf 27061 11226)) (.fork (.leaf 27067 0) (.leaf 27073 7303)))) (.fork (.fork (.fork (.leaf 27077 11941) (.leaf 27091 0)) (.fork (.leaf 27103 0) (.leaf 27107 0))) (.fork (.fork (.leaf 27109 2431) (.leaf 27127 0)) (.fork (.leaf 27143 0) (.leaf 27179 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 27191 0) (.leaf 27197 8300)) (.fork (.leaf 27211 0) (.leaf 27239 0))) (.fork (.fork (.leaf 27241 6769) (.leaf 27253 6591)) (.fork (.leaf 27259 0) (.leaf 27271 0)))) (.fork (.fork (.fork (.leaf 27277 7931) (.leaf 27281 6650)) (.fork (.leaf 27283 0) (.leaf 27299 0))) (.fork (.fork (.leaf 27329 1259) (.leaf 27337 6501)) (.fork (.leaf 27361 2982) (.leaf 27367 0)))))
    (.fork (.fork (.fork (.fork (.leaf 27397 6548) (.leaf 27407 0)) (.fork (.leaf 27409 8352) (.leaf 27427 0))) (.fork (.fork (.leaf 27431 0) (.leaf 27437 9443)) (.fork (.leaf 27449 11494) (.leaf 27457 6599)))) (.fork (.fork (.fork (.leaf 27479 0) (.leaf 27481 5163)) (.fork (.leaf 27487 0) (.leaf 27509 11216))) (.fork (.fork (.leaf 27527 0) (.leaf 27529 13579)) (.fork (.leaf 27539 0) (.leaf 27541 3489)))))))) (.band 27551 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 27551 0) (.leaf 27581 5483)) (.fork (.leaf 27583 0) (.leaf 27611 0))) (.fork (.fork (.leaf 27617 9284) (.leaf 27631 0)) (.fork (.leaf 27647 0) (.leaf 27653 6119)))) (.fork (.fork (.fork (.leaf 27673 12600) (.leaf 27689 832)) (.fork (.leaf 27691 0) (.leaf 27697 4243))) (.fork (.fork (.leaf 27701 7521) (.leaf 27733 6055)) (.fork (.leaf 27737 2875) (.leaf 27739 0)))))
    (.fork (.fork (.fork (.fork (.leaf 27743 0) (.leaf 27749 4401)) (.fork (.leaf 27751 0) (.leaf 27763 0))) (.fork (.fork (.leaf 27767 0) (.leaf 27773 527)) (.fork (.leaf 27779 0) (.leaf 27791 0)))) (.fork (.fork (.fork (.leaf 27793 4376) (.leaf 27799 0)) (.fork (.leaf 27803 0) (.leaf 27809 2955))) (.fork (.fork (.leaf 27817 6598) (.leaf 27823 0)) (.fork (.leaf 27827 0) (.leaf 27847 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 27851 0) (.leaf 27883 0)) (.fork (.leaf 27893 13863) (.leaf 27901 3213))) (.fork (.fork (.leaf 27917 5886) (.leaf 27919 0)) (.fork (.leaf 27941 8165) (.leaf 27943 0)))) (.fork (.fork (.fork (.leaf 27947 0) (.leaf 27953 3515)) (.fork (.leaf 27961 11844) (.leaf 27967 0))) (.fork (.fork (.leaf 27983 0) (.leaf 27997 13324)) (.fork (.leaf 28001 8575) (.leaf 28019 0)))))
    (.fork (.fork (.fork (.fork (.leaf 28027 0) (.leaf 28031 0)) (.fork (.leaf 28051 0) (.leaf 28057 4137))) (.fork (.fork (.leaf 28069 12408) (.leaf 28081 3679)) (.fork (.leaf 28087 0) (.leaf 28097 5572)))) (.fork (.fork (.fork (.leaf 28099 0) (.leaf 28109 8065)) (.fork (.leaf 28111 0) (.leaf 28123 0))) (.fork (.fork (.leaf 28151 0) (.leaf 28163 0)) (.fork (.leaf 28181 12393) (.leaf 28183 0))))))))) (.fork (.band 28201 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 28201 12162) (.leaf 28211 0)) (.fork (.leaf 28219 0) (.leaf 28229 3335))) (.fork (.fork (.leaf 28277 9551) (.leaf 28279 0)) (.fork (.leaf 28283 0) (.leaf 28289 4235)))) (.fork (.fork (.fork (.leaf 28297 2288) (.leaf 28307 0)) (.fork (.leaf 28309 10917) (.leaf 28319 0))) (.fork (.fork (.leaf 28349 3708) (.leaf 28351 0)) (.fork (.leaf 28387 0) (.leaf 28393 2197)))))
    (.fork (.fork (.fork (.fork (.leaf 28403 0) (.leaf 28409 533)) (.fork (.leaf 28411 0) (.leaf 28429 7013))) (.fork (.fork (.leaf 28433 4676) (.leaf 28439 0)) (.fork (.leaf 28447 0) (.leaf 28463 0)))) (.fork (.fork (.fork (.leaf 28477 5363) (.leaf 28493 6896)) (.fork (.leaf 28499 0) (.leaf 28513 13408))) (.fork (.fork (.leaf 28517 12884) (.leaf 28537 8622)) (.fork (.leaf 28541 13097) (.leaf 28547 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 28549 5391) (.leaf 28559 0)) (.fork (.leaf 28571 0) (.leaf 28573 11477))) (.fork (.fork (.leaf 28579 0) (.leaf 28591 0)) (.fork (.leaf 28597 4738) (.leaf 28603 0)))) (.fork (.fork (.fork (.leaf 28607 0) (.leaf 28619 0)) (.fork (.leaf 28621 7784) (.leaf 28627 0))) (.fork (.fork (.leaf 28631 0) (.leaf 28643 0)) (.fork (.leaf 28649 10535) (.leaf 28657 10946)))))
    (.fork (.fork (.fork (.fork (.leaf 28661 2883) (.leaf 28663 0)) (.fork (.leaf 28669 2259) (.leaf 28687 0))) (.fork (.fork (.leaf 28697 7386) (.leaf 28703 0)) (.fork (.leaf 28711 0) (.leaf 28723 0)))) (.fork (.fork (.fork (.leaf 28729 14175) (.leaf 28751 0)) (.fork (.leaf 28753 12494) (.leaf 28759 0))) (.fork (.fork (.leaf 28771 0) (.leaf 28789 6723)) (.fork (.leaf 28793 7977) (.leaf 28807 0)))))))) (.fork (.band 28813 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 28813 5885) (.leaf 28817 12618)) (.fork (.leaf 28837 537) (.leaf 28843 0))) (.fork (.fork (.leaf 28859 0) (.leaf 28867 0)) (.fork (.leaf 28871 0) (.leaf 28879 0)))) (.fork (.fork (.fork (.leaf 28901 170) (.leaf 28909 9693)) (.fork (.leaf 28921 8994) (.leaf 28927 0))) (.fork (.fork (.leaf 28933 916) (.leaf 28949 12431)) (.fork (.leaf 28961 13024) (.leaf 28979 0)))))
    (.fork (.fork (.fork (.fork (.leaf 29009 2693) (.leaf 29017 3828)) (.fork (.leaf 29021 5292) (.leaf 29023 0))) (.fork (.fork (.leaf 29027 0) (.leaf 29033 14326)) (.fork (.leaf 29059 0) (.leaf 29063 0)))) (.fork (.fork (.fork (.leaf 29077 2978) (.leaf 29101 5313)) (.fork (.leaf 29123 0) (.leaf 29129 9251))) (.fork (.fork (.leaf 29131 0) (.leaf 29137 1207)) (.fork (.leaf 29147 0) (.leaf 29153 3871))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 29167 0) (.leaf 29173 10009)) (.fork (.leaf 29179 0) (.leaf 29191 0))) (.fork (.fork (.leaf 29201 3287) (.leaf 29207 0)) (.fork (.leaf 29209 5276) (.leaf 29221 9215)))) (.fork (.fork (.fork (.leaf 29231 0) (.leaf 29243 0)) (.fork (.leaf 29251 0) (.leaf 29269 9576))) (.fork (.fork (.leaf 29287 0) (.leaf 29297 13755)) (.fork (.leaf 29303 0) (.leaf 29311 0)))))
    (.fork (.fork (.fork (.fork (.leaf 29327 0) (.leaf 29333 3864)) (.fork (.leaf 29339 0) (.leaf 29347 0))) (.fork (.fork (.leaf 29363 0) (.leaf 29383 0)) (.fork (.leaf 29387 0) (.leaf 29389 9208)))) (.fork (.fork (.fork (.leaf 29399 0) (.leaf 29401 8611)) (.fork (.leaf 29411 0) (.leaf 29423 0))) (.fork (.fork (.leaf 29429 6405) (.leaf 29437 10501)) (.fork (.leaf 29443 0) (.leaf 29453 6152)))))))) (.band 29473 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 29473 3386) (.leaf 29483 0)) (.fork (.leaf 29501 8374) (.leaf 29527 0))) (.fork (.fork (.leaf 29531 0) (.leaf 29537 5956)) (.fork (.leaf 29567 0) (.leaf 29569 6099)))) (.fork (.fork (.fork (.leaf 29573 8538) (.leaf 29581 10514)) (.fork (.leaf 29587 0) (.leaf 29599 0))) (.fork (.fork (.leaf 29611 0) (.leaf 29629 10980)) (.fork (.leaf 29633 8442) (.leaf 29641 13347)))))
    (.fork (.fork (.fork (.fork (.leaf 29663 0) (.leaf 29669 5250)) (.fork (.leaf 29671 0) (.leaf 29683 0))) (.fork (.fork (.leaf 29717 879) (.leaf 29723 0)) (.fork (.leaf 29741 7173) (.leaf 29753 9168)))) (.fork (.fork (.fork (.leaf 29759 0) (.leaf 29761 9713)) (.fork (.leaf 29789 11646) (.leaf 29803 0))) (.fork (.fork (.leaf 29819 0) (.leaf 29833 4560)) (.fork (.leaf 29837 13138) (.leaf 29851 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 29863 0) (.leaf 29867 0)) (.fork (.leaf 29873 14068) (.leaf 29879 0))) (.fork (.fork (.leaf 29881 11655) (.leaf 29917 8048)) (.fork (.leaf 29921 547) (.leaf 29927 0)))) (.fork (.fork (.fork (.leaf 29947 0) (.leaf 29959 0)) (.fork (.leaf 29983 0) (.leaf 29989 11819))) (.fork (.fork (.leaf 30011 0) (.leaf 30013 245)) (.fork (.leaf 30029 9026) (.leaf 30047 0)))))
    (.fork (.fork (.fork (.fork (.leaf 30059 0) (.leaf 30071 0)) (.fork (.leaf 30089 8086) (.leaf 30091 0))) (.fork (.fork (.leaf 30097 2334) (.leaf 30103 0)) (.fork (.leaf 30109 388) (.leaf 30113 2626)))) (.fork (.fork (.fork (.leaf 30119 0) (.leaf 30133 5514)) (.fork (.leaf 30137 868) (.leaf 30139 0))) (.fork (.fork (.leaf 30161 6782) (.leaf 30169 3517)) (.fork (.leaf 30181 4745) (.leaf 30187 0)))))))))))))
    (.fork (.fork (.fork (.fork (.band 30197 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 30197 14398) (.leaf 30203 0)) (.fork (.leaf 30211 0) (.leaf 30223 0))) (.fork (.fork (.leaf 30241 14807) (.leaf 30253 8394)) (.fork (.leaf 30259 0) (.leaf 30269 4095)))) (.fork (.fork (.fork (.leaf 30271 0) (.leaf 30293 2492)) (.fork (.leaf 30307 0) (.leaf 30313 8988))) (.fork (.fork (.leaf 30319 0) (.leaf 30323 0)) (.fork (.leaf 30341 13093) (.leaf 30347 0)))))
    (.fork (.fork (.fork (.fork (.leaf 30367 0) (.leaf 30389 1820)) (.fork (.leaf 30391 0) (.leaf 30403 0))) (.fork (.fork (.leaf 30427 0) (.leaf 30431 0)) (.fork (.leaf 30449 2130) (.leaf 30467 0)))) (.fork (.fork (.fork (.leaf 30469 940) (.leaf 30491 0)) (.fork (.leaf 30493 10828) (.leaf 30497 13173))) (.fork (.fork (.leaf 30509 10252) (.leaf 30517 6054)) (.fork (.leaf 30529 4326) (.leaf 30539 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 30553 7226) (.leaf 30557 12971)) (.fork (.leaf 30559 0) (.leaf 30577 15093))) (.fork (.fork (.leaf 30593 11175) (.leaf 30631 0)) (.fork (.leaf 30637 9684) (.leaf 30643 0)))) (.fork (.fork (.fork (.leaf 30649 7197) (.leaf 30661 5081)) (.fork (.leaf 30671 0) (.leaf 30677 1997))) (.fork (.fork (.leaf 30689 3858) (.leaf 30697 13281)) (.fork (.leaf 30703 0) (.leaf 30707 0)))))
    (.fork (.fork (.fork (.fork (.leaf 30713 12072) (.leaf 30727 0)) (.fork (.leaf 30757 11220) (.leaf 30763 0))) (.fork (.fork (.leaf 30773 11053) (.leaf 30781 12517)) (.fork (.leaf 30803 0) (.leaf 30809 10568)))) (.fork (.fork (.fork (.leaf 30817 11104) (.leaf 30829 13365)) (.fork (.leaf 30839 0) (.leaf 30841 8477))) (.fork (.fork (.leaf 30851 0) (.leaf 30853 1511)) (.fork (.leaf 30859 0) (.leaf 30869 14872)))))))) (.band 30871 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 30871 0) (.leaf 30881 1941)) (.fork (.leaf 30893 7625) (.leaf 30911 0))) (.fork (.fork (.leaf 30931 0) (.leaf 30937 14395)) (.fork (.leaf 30941 5826) (.leaf 30949 12026)))) (.fork (.fork (.fork (.leaf 30971 0) (.leaf 30977 176)) (.fork (.leaf 30983 0) (.leaf 31013 12455))) (.fork (.fork (.leaf 31019 0) (.leaf 31033 3510)) (.fork (.leaf 31039 0) (.leaf 31051 0)))))
    (.fork (.fork (.fork (.fork (.leaf 31063 0) (.leaf 31069 1506)) (.fork (.leaf 31079 0) (.leaf 31081 4812))) (.fork (.fork (.leaf 31091 0) (.leaf 31121 10057)) (.fork (.leaf 31123 0) (.leaf 31139 0)))) (.fork (.fork (.fork (.leaf 31147 0) (.leaf 31151 0)) (.fork (.leaf 31153 8144) (.leaf 31159 0))) (.fork (.fork (.leaf 31177 6381) (.leaf 31181 1628)) (.fork (.leaf 31183 0) (.leaf 31189 5051))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 31193 2296) (.leaf 31219 0)) (.fork (.leaf 31223 0) (.leaf 31231 0))) (.fork (.fork (.leaf 31237 13105) (.leaf 31247 0)) (.fork (.leaf 31249 10230) (.leaf 31253 13474)))) (.fork (.fork (.fork (.leaf 31259 0) (.leaf 31267 0)) (.fork (.leaf 31271 0) (.leaf 31277 9232))) (.fork (.fork (.leaf 31307 0) (.leaf 31319 0)) (.fork (.leaf 31321 9301) (.leaf 31327 0)))))
    (.fork (.fork (.fork (.fork (.leaf 31333 15578) (.leaf 31337 6588)) (.fork (.leaf 31357 4768) (.leaf 31379 0))) (.fork (.fork (.leaf 31387 0) (.leaf 31391 0)) (.fork (.leaf 31393 3902) (.leaf 31397 7215)))) (.fork (.fork (.fork (.leaf 31469 1351) (.leaf 31477 13410)) (.fork (.leaf 31481 2023) (.leaf 31489 12068))) (.fork (.fork (.leaf 31511 0) (.leaf 31513 12555)) (.fork (.leaf 31517 2807) (.leaf 31531 0))))))))) (.fork (.band 31541 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 31541 7037) (.leaf 31543 0)) (.fork (.leaf 31547 0) (.leaf 31567 0))) (.fork (.fork (.leaf 31573 13838) (.leaf 31583 0)) (.fork (.leaf 31601 1257) (.leaf 31607 0)))) (.fork (.fork (.fork (.leaf 31627 0) (.leaf 31643 0)) (.fork (.leaf 31649 14830) (.leaf 31657 3668))) (.fork (.fork (.leaf 31663 0) (.leaf 31667 0)) (.fork (.leaf 31687 0) (.leaf 31699 0)))))
    (.fork (.fork (.fork (.fork (.leaf 31721 3033) (.leaf 31723 0)) (.fork (.leaf 31727 0) (.leaf 31729 11114))) (.fork (.fork (.leaf 31741 12065) (.leaf 31751 0)) (.fork (.leaf 31769 7583) (.leaf 31771 0)))) (.fork (.fork (.fork (.leaf 31793 2033) (.leaf 31799 0)) (.fork (.leaf 31817 15366) (.leaf 31847 0))) (.fork (.fork (.leaf 31849 3281) (.leaf 31859 0)) (.fork (.leaf 31873 1041) (.leaf 31883 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 31891 0) (.leaf 31907 0)) (.fork (.leaf 31957 3122) (.leaf 31963 0))) (.fork (.fork (.leaf 31973 3772) (.leaf 31981 11340)) (.fork (.leaf 31991 0) (.leaf 32003 0)))) (.fork (.fork (.fork (.leaf 32009 10754) (.leaf 32027 0)) (.fork (.leaf 32029 9115) (.leaf 32051 0))) (.fork (.fork (.leaf 32057 8059) (.leaf 32059 0)) (.fork (.leaf 32063 0) (.leaf 32069 4215)))))
    (.fork (.fork (.fork (.fork (.leaf 32077 5376) (.leaf 32083 0)) (.fork (.leaf 32089 9893) (.leaf 32099 0))) (.fork (.fork (.leaf 32117 2158) (.leaf 32119 0)) (.fork (.leaf 32141 3232) (.leaf 32143 0)))) (.fork (.fork (.fork (.leaf 32159 0) (.leaf 32173 12115)) (.fork (.leaf 32183 0) (.leaf 32189 2649))) (.fork (.fork (.leaf 32191 0) (.leaf 32203 0)) (.fork (.leaf 32213 5610) (.leaf 32233 3354)))))))) (.band 32237 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 32237 11526) (.leaf 32251 0)) (.fork (.leaf 32257 1448) (.leaf 32261 5784))) (.fork (.fork (.leaf 32297 10104) (.leaf 32299 0)) (.fork (.leaf 32303 0) (.leaf 32309 10346)))) (.fork (.fork (.fork (.leaf 32321 402) (.leaf 32323 0)) (.fork (.leaf 32327 0) (.leaf 32341 12627))) (.fork (.fork (.leaf 32353 15171) (.leaf 32359 0)) (.fork (.leaf 32363 0) (.leaf 32369 13178)))))
    (.fork (.fork (.fork (.fork (.leaf 32371 0) (.leaf 32377 10982)) (.fork (.leaf 32381 9333) (.leaf 32401 180))) (.fork (.fork (.leaf 32411 0) (.leaf 32413 6009)) (.fork (.leaf 32423 0) (.leaf 32429 8435)))) (.fork (.fork (.fork (.leaf 32441 1631) (.leaf 32443 0)) (.fork (.leaf 32467 0) (.leaf 32479 0))) (.fork (.fork (.leaf 32491 0) (.leaf 32497 1662)) (.fork (.leaf 32503 0) (.leaf 32507 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 32531 0) (.leaf 32533 14208)) (.fork (.leaf 32537 13908) (.leaf 32561 744))) (.fork (.fork (.leaf 32563 0) (.leaf 32569 15018)) (.fork (.leaf 32573 2938) (.leaf 32579 0)))) (.fork (.fork (.fork (.leaf 32587 0) (.leaf 32603 0)) (.fork (.leaf 32609 4740) (.leaf 32611 0))) (.fork (.fork (.leaf 32621 7484) (.leaf 32633 1886)) (.fork (.leaf 32647 0) (.leaf 32653 4607)))))
    (.fork (.fork (.fork (.fork (.leaf 32687 0) (.leaf 32693 8590)) (.fork (.leaf 32707 0) (.leaf 32713 974))) (.fork (.fork (.leaf 32717 11332) (.leaf 32719 0)) (.fork (.leaf 32749 15645) (.leaf 32771 0)))) (.fork (.fork (.fork (.leaf 32779 0) (.leaf 32783 0)) (.fork (.leaf 32789 6087) (.leaf 32797 5436))) (.fork (.fork (.leaf 32801 16074) (.leaf 32803 0)) (.fork (.leaf 32831 0) (.leaf 32833 573)))))))))) (.fork (.fork (.band 32839 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 32839 0) (.leaf 32843 0)) (.fork (.leaf 32869 5220) (.leaf 32887 0))) (.fork (.fork (.leaf 32909 11278) (.leaf 32911 0)) (.fork (.leaf 32917 12466) (.leaf 32933 11365)))) (.fork (.fork (.fork (.leaf 32939 0) (.leaf 32941 1104)) (.fork (.leaf 32957 2367) (.leaf 32969 11125))) (.fork (.fork (.leaf 32971 0) (.leaf 32983 0)) (.fork (.leaf 32987 0) (.leaf 32993 13844)))))
    (.fork (.fork (.fork (.fork (.leaf 32999 0) (.leaf 33013 13810)) (.fork (.leaf 33023 0) (.leaf 33029 10924))) (.fork (.fork (.leaf 33037 6556) (.leaf 33049 4758)) (.fork (.leaf 33053 14298) (.leaf 33071 0)))) (.fork (.fork (.fork (.leaf 33073 11486) (.leaf 33083 0)) (.fork (.leaf 33091 0) (.leaf 33107 0))) (.fork (.fork (.leaf 33113 6117) (.leaf 33119 0)) (.fork (.leaf 33149 13296) (.leaf 33151 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 33161 1649) (.leaf 33179 0)) (.fork (.leaf 33181 6196) (.leaf 33191 0))) (.fork (.fork (.leaf 33199 0) (.leaf 33203 0)) (.fork (.leaf 33211 0) (.leaf 33223 0)))) (.fork (.fork (.fork (.leaf 33247 0) (.leaf 33287 0)) (.fork (.leaf 33289 15932) (.leaf 33301 3636))) (.fork (.fork (.leaf 33311 0) (.leaf 33317 15107)) (.fork (.leaf 33329 7047) (.leaf 33331 0)))))
    (.fork (.fork (.fork (.fork (.leaf 33343 0) (.leaf 33347 0)) (.fork (.leaf 33349 15575) (.leaf 33353 14649))) (.fork (.fork (.leaf 33359 0) (.leaf 33377 14982)) (.fork (.leaf 33391 0) (.leaf 33403 0)))) (.fork (.fork (.fork (.leaf 33409 5678) (.leaf 33413 13769)) (.fork (.leaf 33427 0) (.leaf 33457 16524))) (.fork (.fork (.leaf 33461 13860) (.leaf 33469 12602)) (.fork (.leaf 33479 0) (.leaf 33487 0)))))))) (.band 33493 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 33493 16655) (.leaf 33503 0)) (.fork (.leaf 33521 1885) (.leaf 33529 9497))) (.fork (.fork (.leaf 33533 5463) (.leaf 33547 0)) (.fork (.leaf 33563 0) (.leaf 33569 5094)))) (.fork (.fork (.fork (.leaf 33577 13164) (.leaf 33581 3760)) (.fork (.leaf 33587 0) (.leaf 33589 10095))) (.fork (.fork (.leaf 33599 0) (.leaf 33601 12195)) (.fork (.leaf 33613 3616) (.leaf 33617 10019)))))
    (.fork (.fork (.fork (.fork (.leaf 33619 0) (.leaf 33623 0)) (.fork (.leaf 33629 14754) (.leaf 33637 5759))) (.fork (.fork (.leaf 33641 15975) (.leaf 33647 0)) (.fork (.leaf 33679 0) (.leaf 33703 0)))) (.fork (.fork (.fork (.leaf 33713 6875) (.leaf 33721 5338)) (.fork (.leaf 33739 0) (.leaf 33749 9457))) (.fork (.fork (.leaf 33751 0) (.leaf 33757 11446)) (.fork (.leaf 33767 0) (.leaf 33769 13695))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 33773 10347) (.leaf 33791 0)) (.fork (.leaf 33797 4276) (.leaf 33809 8845))) (.fork (.fork (.leaf 33811 0) (.leaf 33827 0)) (.fork (.leaf 33829 8792) (.leaf 33851 0)))) (.fork (.fork (.fork (.leaf 33857 184) (.leaf 33863 0)) (.fork (.leaf 33871 0) (.leaf 33889 11852))) (.fork (.fork (.leaf 33893 10092) (.leaf 33911 0)) (.fork (.leaf 33923 0) (.leaf 33931 0)))))
    (.fork (.fork (.fork (.fork (.leaf 33937 7562) (.leaf 33941 15773)) (.fork (.leaf 33961 1180) (.leaf 33967 0))) (.fork (.fork (.leaf 33997 15045) (.leaf 34019 0)) (.fork (.leaf 34031 0) (.leaf 34033 3269)))) (.fork (.fork (.fork (.leaf 34039 0) (.leaf 34057 941)) (.fork (.leaf 34061 261) (.leaf 34123 0))) (.fork (.fork (.leaf 34127 0) (.leaf 34129 12350)) (.fork (.leaf 34141 4392) (.leaf 34147 0))))))))) (.fork (.band 34157 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 34157 6679) (.leaf 34159 0)) (.fork (.leaf 34171 0) (.leaf 34183 0))) (.fork (.fork (.leaf 34211 0) (.leaf 34213 2068)) (.fork (.leaf 34217 5393) (.leaf 34231 0)))) (.fork (.fork (.fork (.leaf 34253 1746) (.leaf 34259 0)) (.fork (.leaf 34261 5741) (.leaf 34267 0))) (.fork (.fork (.leaf 34273 15919) (.leaf 34283 0)) (.fork (.leaf 34297 6524) (.leaf 34301 9668)))))
    (.fork (.fork (.fork (.fork (.leaf 34303 0) (.leaf 34313 10526)) (.fork (.leaf 34319 0) (.leaf 34327 0))) (.fork (.fork (.leaf 34337 4064) (.leaf 34351 0)) (.fork (.leaf 34361 16326) (.leaf 34367 0)))) (.fork (.fork (.fork (.leaf 34369 14305) (.leaf 34381 2522)) (.fork (.leaf 34403 0) (.leaf 34421 12280))) (.fork (.fork (.leaf 34429 8440) (.leaf 34439 0)) (.fork (.leaf 34457 587) (.leaf 34469 9454))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 34471 0) (.leaf 34483 0)) (.fork (.leaf 34487 0) (.leaf 34499 0))) (.fork (.fork (.leaf 34501 16457) (.leaf 34511 0)) (.fork (.leaf 34513 7544) (.leaf 34519 0)))) (.fork (.fork (.fork (.leaf 34537 3763) (.leaf 34543 0)) (.fork (.leaf 34549 13446) (.leaf 34583 0))) (.fork (.fork (.leaf 34589 11442) (.leaf 34591 0)) (.fork (.leaf 34603 0) (.leaf 34607 0)))))
    (.fork (.fork (.fork (.fork (.leaf 34613 11399) (.leaf 34631 0)) (.fork (.leaf 34649 2427) (.leaf 34651 0))) (.fork (.fork (.leaf 34667 0) (.leaf 34673 12886)) (.fork (.leaf 34679 0) (.leaf 34687 0)))) (.fork (.fork (.fork (.leaf 34693 11368) (.leaf 34703 0)) (.fork (.leaf 34721 8135) (.leaf 34729 8187))) (.fork (.fork (.leaf 34739 0) (.leaf 34747 0)) (.fork (.leaf 34757 2590) (.leaf 34759 0)))))))) (.band 34763 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 34763 0) (.leaf 34781 8591)) (.fork (.leaf 34807 0) (.leaf 34819 0))) (.fork (.fork (.leaf 34841 17084) (.leaf 34843 0)) (.fork (.leaf 34847 0) (.leaf 34849 13648)))) (.fork (.fork (.fork (.leaf 34871 0) (.leaf 34877 11369)) (.fork (.leaf 34883 0) (.leaf 34897 5573))) (.fork (.fork (.leaf 34913 6698) (.leaf 34919 0)) (.fork (.leaf 34939 0) (.leaf 34949 10365)))))
    (.fork (.fork (.fork (.fork (.leaf 34961 3931) (.leaf 34963 0)) (.fork (.leaf 34981 12193) (.leaf 35023 0))) (.fork (.fork (.leaf 35027 0) (.leaf 35051 0)) (.fork (.leaf 35053 4466) (.leaf 35059 0)))) (.fork (.fork (.fork (.leaf 35069 10502) (.leaf 35081 4004)) (.fork (.leaf 35083 0) (.leaf 35089 6136))) (.fork (.fork (.leaf 35099 0) (.leaf 35107 0)) (.fork (.leaf 35111 0) (.leaf 35117 11794))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 35129 2137) (.leaf 35141 14677)) (.fork (.leaf 35149 17188) (.leaf 35153 15653))) (.fork (.fork (.leaf 35159 0) (.leaf 35171 0)) (.fork (.leaf 35201 13000) (.leaf 35221 12687)))) (.fork (.fork (.fork (.leaf 35227 0) (.leaf 35251 0)) (.fork (.leaf 35257 14502) (.leaf 35267 0))) (.fork (.fork (.leaf 35279 0) (.leaf 35281 13758)) (.fork (.leaf 35291 0) (.leaf 35311 0)))))
    (.fork (.fork (.fork (.fork (.leaf 35317 9946) (.leaf 35323 0)) (.fork (.leaf 35327 0) (.leaf 35339 0))) (.fork (.fork (.leaf 35353 11847) (.leaf 35363 0)) (.fork (.leaf 35381 9371) (.leaf 35393 5083)))) (.fork (.fork (.fork (.leaf 35401 4647) (.leaf 35407 0)) (.fork (.leaf 35419 0) (.leaf 35423 0))) (.fork (.fork (.leaf 35437 14670) (.leaf 35447 0)) (.fork (.leaf 35449 17514) (.leaf 35461 4380)))))))))))
    (.fork (.fork (.fork (.band 35491 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 35491 0) (.leaf 35507 0)) (.fork (.leaf 35509 7426) (.leaf 35521 6912))) (.fork (.fork (.leaf 35527 0) (.leaf 35531 0)) (.fork (.leaf 35533 17163) (.leaf 35537 1738)))) (.fork (.fork (.fork (.leaf 35543 0) (.leaf 35569 4730)) (.fork (.leaf 35573 5179) (.leaf 35591 0))) (.fork (.fork (.leaf 35593 10342) (.leaf 35597 15024)) (.fork (.leaf 35603 0) (.leaf 35617 422)))))
    (.fork (.fork (.fork (.fork (.leaf 35671 0) (.leaf 35677 11235)) (.fork (.leaf 35729 10973) (.leaf 35731 0))) (.fork (.fork (.leaf 35747 0) (.leaf 35753 3824)) (.fork (.leaf 35759 0) (.leaf 35771 0)))) (.fork (.fork (.fork (.leaf 35797 11617) (.leaf 35801 4252)) (.fork (.leaf 35803 0) (.leaf 35809 3479))) (.fork (.fork (.leaf 35831 0) (.leaf 35837 6693)) (.fork (.leaf 35839 0) (.leaf 35851 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 35863 0) (.leaf 35869 15537)) (.fork (.leaf 35879 0) (.leaf 35897 8330))) (.fork (.fork (.leaf 35899 0) (.leaf 35911 0)) (.fork (.leaf 35923 0) (.leaf 35933 15597)))) (.fork (.fork (.fork (.leaf 35951 0) (.leaf 35963 0)) (.fork (.leaf 35969 2870) (.leaf 35977 11231))) (.fork (.fork (.leaf 35983 0) (.leaf 35993 14628)) (.fork (.leaf 35999 0) (.leaf 36007 0)))))
    (.fork (.fork (.fork (.fork (.leaf 36011 0) (.leaf 36013 10617)) (.fork (.leaf 36017 11665) (.leaf 36037 10063))) (.fork (.fork (.leaf 36061 17265) (.leaf 36067 0)) (.fork (.leaf 36073 1343) (.leaf 36083 0)))) (.fork (.fork (.fork (.leaf 36097 5902) (.leaf 36107 0)) (.fork (.leaf 36109 11973) (.leaf 36131 0))) (.fork (.fork (.leaf 36137 2826) (.leaf 36151 0)) (.fork (.leaf 36161 4105) (.leaf 36187 0)))))))) (.band 36191 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 36191 0) (.leaf 36209 16521)) (.fork (.leaf 36217 16947) (.leaf 36229 8801))) (.fork (.fork (.leaf 36241 13203) (.leaf 36251 0)) (.fork (.leaf 36263 0) (.leaf 36269 13935)))) (.fork (.fork (.fork (.leaf 36277 11507) (.leaf 36293 4857)) (.fork (.leaf 36299 0) (.leaf 36307 0))) (.fork (.fork (.leaf 36313 3700) (.leaf 36319 0)) (.fork (.leaf 36341 786) (.leaf 36343 0)))))
    (.fork (.fork (.fork (.fork (.leaf 36353 10667) (.leaf 36373 16588)) (.fork (.leaf 36383 0) (.leaf 36389 12832))) (.fork (.fork (.leaf 36433 11046) (.leaf 36451 0)) (.fork (.leaf 36457 16445) (.leaf 36467 0)))) (.fork (.fork (.fork (.leaf 36469 9224) (.leaf 36473 6150)) (.fork (.leaf 36479 0) (.leaf 36493 11667))) (.fork (.fork (.leaf 36497 9172) (.leaf 36523 0)) (.fork (.leaf 36527 0) (.leaf 36529 5331))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 36541 1731) (.leaf 36551 0)) (.fork (.leaf 36559 0) (.leaf 36563 0))) (.fork (.fork (.leaf 36571 0) (.leaf 36583 0)) (.fork (.leaf 36587 0) (.leaf 36599 0)))) (.fork (.fork (.fork (.leaf 36607 0) (.leaf 36629 6362)) (.fork (.leaf 36637 428) (.leaf 36643 0))) (.fork (.fork (.leaf 36653 4025) (.leaf 36671 0)) (.fork (.leaf 36677 7873) (.leaf 36683 0)))))
    (.fork (.fork (.fork (.fork (.leaf 36691 0) (.leaf 36697 11860)) (.fork (.leaf 36709 17411) (.leaf 36713 11912))) (.fork (.fork (.leaf 36721 271) (.leaf 36739 0)) (.fork (.leaf 36749 2340) (.leaf 36761 8139)))) (.fork (.fork (.fork (.leaf 36767 0) (.leaf 36779 0)) (.fork (.leaf 36781 16694) (.leaf 36787 0))) (.fork (.fork (.leaf 36791 0) (.leaf 36793 3146)) (.fork (.leaf 36809 18190) (.leaf 36821 4549))))))))) (.fork (.band 36833 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 36833 4893) (.leaf 36847 0)) (.fork (.leaf 36857 16698) (.leaf 36871 0))) (.fork (.fork (.leaf 36877 9756) (.leaf 36887 0)) (.fork (.leaf 36899 0) (.leaf 36901 15523)))) (.fork (.fork (.fork (.leaf 36913 10574) (.leaf 36919 0)) (.fork (.leaf 36923 0) (.leaf 36929 6388))) (.fork (.fork (.leaf 36931 0) (.leaf 36943 0)) (.fork (.leaf 36947 0) (.leaf 36973 1814)))))
    (.fork (.fork (.fork (.fork (.leaf 36979 0) (.leaf 36997 3779)) (.fork (.leaf 37003 0) (.leaf 37013 8110))) (.fork (.fork (.leaf 37019 0) (.leaf 37021 8120)) (.fork (.leaf 37039 0) (.leaf 37049 694)))) (.fork (.fork (.fork (.leaf 37057 1552) (.leaf 37061 9558)) (.fork (.leaf 37087 0) (.leaf 37097 2940))) (.fork (.fork (.leaf 37117 17431) (.leaf 37123 0)) (.fork (.leaf 37139 0) (.leaf 37159 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 37171 0) (.leaf 37181 15528)) (.fork (.leaf 37189 4502) (.leaf 37199 0))) (.fork (.fork (.leaf 37201 9609) (.leaf 37217 10362)) (.fork (.leaf 37223 0) (.leaf 37243 0)))) (.fork (.fork (.fork (.leaf 37253 18530) (.leaf 37273 14750)) (.fork (.leaf 37277 7510) (.leaf 37307 0))) (.fork (.fork (.leaf 37309 3982) (.leaf 37313 4640)) (.fork (.leaf 37321 10268) (.leaf 37337 10755)))))
    (.fork (.fork (.fork (.fork (.leaf 37339 0) (.leaf 37357 12828)) (.fork (.leaf 37361 15348) (.leaf 37363 0))) (.fork (.fork (.leaf 37369 14113) (.leaf 37379 0)) (.fork (.leaf 37397 1991) (.leaf 37409 4385)))) (.fork (.fork (.fork (.leaf 37423 0) (.leaf 37441 14768)) (.fork (.leaf 37447 0) (.leaf 37463 0))) (.fork (.fork (.leaf 37483 0) (.leaf 37489 4491)) (.fork (.leaf 37493 10328) (.leaf 37501 9267)))))))) (.band 37507 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 37507 0) (.leaf 37511 0)) (.fork (.leaf 37517 15719) (.leaf 37529 11410))) (.fork (.fork (.leaf 37537 13437) (.leaf 37547 0)) (.fork (.leaf 37549 11707) (.leaf 37561 4574)))) (.fork (.fork (.fork (.leaf 37567 0) (.leaf 37571 0)) (.fork (.leaf 37573 14601) (.leaf 37579 0))) (.fork (.fork (.leaf 37589 13613) (.leaf 37591 0)) (.fork (.leaf 37607 0) (.leaf 37619 0)))))
    (.fork (.fork (.fork (.fork (.leaf 37633 15905) (.leaf 37643 0)) (.fork (.leaf 37649 5657) (.leaf 37657 14545))) (.fork (.fork (.leaf 37663 0) (.leaf 37691 0)) (.fork (.leaf 37693 12331) (.leaf 37699 0)))) (.fork (.fork (.fork (.leaf 37717 8360) (.leaf 37747 0)) (.fork (.leaf 37781 10141) (.leaf 37783 0))) (.fork (.fork (.leaf 37799 0) (.leaf 37811 0)) (.fork (.leaf 37813 275) (.leaf 37831 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 37847 0) (.leaf 37853 16793)) (.fork (.leaf 37861 2537) (.leaf 37871 0))) (.fork (.fork (.leaf 37879 0) (.leaf 37889 1135)) (.fork (.leaf 37897 2894) (.leaf 37907 0)))) (.fork (.fork (.fork (.leaf 37951 0) (.leaf 37957 11180)) (.fork (.leaf 37963 0) (.leaf 37967 0))) (.fork (.fork (.leaf 37987 0) (.leaf 37991 0)) (.fork (.leaf 37993 8013) (.leaf 37997 9989)))))
    (.fork (.fork (.fork (.fork (.leaf 38011 0) (.leaf 38039 0)) (.fork (.leaf 38047 0) (.leaf 38053 8815))) (.fork (.fork (.leaf 38069 617) (.leaf 38083 0)) (.fork (.leaf 38113 7289) (.leaf 38119 0)))) (.fork (.fork (.fork (.leaf 38149 8895) (.leaf 38153 7915)) (.fork (.leaf 38167 0) (.leaf 38177 7080))) (.fork (.fork (.leaf 38183 0) (.leaf 38189 2658)) (.fork (.leaf 38197 9440) (.leaf 38201 6294)))))))))) (.fork (.fork (.band 38219 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 38219 0) (.leaf 38231 0)) (.fork (.leaf 38237 4648) (.leaf 38239 0))) (.fork (.fork (.leaf 38261 6114) (.leaf 38273 1190)) (.fork (.leaf 38281 11975) (.leaf 38287 0)))) (.fork (.fork (.fork (.leaf 38299 0) (.leaf 38303 0)) (.fork (.leaf 38317 12566) (.leaf 38321 5386))) (.fork (.fork (.leaf 38327 0) (.leaf 38329 1491)) (.fork (.leaf 38333 5945) (.leaf 38351 0)))))
    (.fork (.fork (.fork (.fork (.leaf 38371 0) (.leaf 38377 7620)) (.fork (.leaf 38393 10431) (.leaf 38431 0))) (.fork (.fork (.leaf 38447 0) (.leaf 38449 17767)) (.fork (.leaf 38453 1056) (.leaf 38459 0)))) (.fork (.fork (.fork (.leaf 38461 3264) (.leaf 38501 6282)) (.fork (.leaf 38543 0) (.leaf 38557 14404))) (.fork (.fork (.leaf 38561 11181) (.leaf 38567 0)) (.fork (.leaf 38569 10931) (.leaf 38593 6774))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 38603 0) (.leaf 38609 15039)) (.fork (.leaf 38611 0) (.leaf 38629 3347))) (.fork (.fork (.leaf 38639 0) (.leaf 38651 0)) (.fork (.leaf 38653 6606) (.leaf 38669 9490)))) (.fork (.fork (.fork (.leaf 38671 0) (.leaf 38677 1536)) (.fork (.leaf 38693 13232) (.leaf 38699 0))) (.fork (.fork (.leaf 38707 0) (.leaf 38711 0)) (.fork (.leaf 38713 13509) (.leaf 38723 0)))))
    (.fork (.fork (.fork (.fork (.leaf 38729 11465) (.leaf 38737 9015)) (.fork (.leaf 38747 0) (.leaf 38749 3619))) (.fork (.fork (.leaf 38767 0) (.leaf 38783 0)) (.fork (.leaf 38791 0) (.leaf 38803 0)))) (.fork (.fork (.fork (.leaf 38821 17323) (.leaf 38833 7165)) (.fork (.leaf 38839 0) (.leaf 38851 0))) (.fork (.fork (.leaf 38861 12219) (.leaf 38867 0)) (.fork (.leaf 38873 14602) (.leaf 38891 0)))))))) (.band 38903 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 38903 0) (.leaf 38917 5802)) (.fork (.leaf 38921 279) (.leaf 38923 0))) (.fork (.fork (.leaf 38933 15629) (.leaf 38953 16214)) (.fork (.leaf 38959 0) (.leaf 38971 0)))) (.fork (.fork (.fork (.leaf 38977 12242) (.leaf 38993 8842)) (.fork (.leaf 39019 0) (.leaf 39023 0))) (.fork (.fork (.leaf 39041 9362) (.leaf 39043 0)) (.fork (.leaf 39047 0) (.leaf 39079 0)))))
    (.fork (.fork (.fork (.fork (.leaf 39089 17422) (.leaf 39097 10703)) (.fork (.leaf 39103 0) (.leaf 39107 0))) (.fork (.fork (.leaf 39113 3840) (.leaf 39119 0)) (.fork (.leaf 39133 2185) (.leaf 39139 0)))) (.fork (.fork (.fork (.leaf 39157 1009) (.leaf 39161 9303)) (.fork (.leaf 39163 0) (.leaf 39181 17280))) (.fork (.fork (.leaf 39191 0) (.leaf 39199 0)) (.fork (.leaf 39209 13733) (.leaf 39217 15544))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 39227 0) (.leaf 39229 15652)) (.fork (.leaf 39233 18843) (.leaf 39239 0))) (.fork (.fork (.leaf 39241 12163) (.leaf 39251 0)) (.fork (.leaf 39293 1795) (.leaf 39301 2484)))) (.fork (.fork (.fork (.leaf 39313 627) (.leaf 39317 14389)) (.fork (.leaf 39323 0) (.leaf 39341 17626))) (.fork (.fork (.leaf 39343 0) (.leaf 39359 0)) (.fork (.leaf 39367 0) (.leaf 39371 0)))))
    (.fork (.fork (.fork (.fork (.leaf 39373 12130) (.leaf 39383 0)) (.fork (.leaf 39397 9488) (.leaf 39409 3834))) (.fork (.fork (.leaf 39419 0) (.leaf 39439 0)) (.fork (.leaf 39443 0) (.leaf 39451 0)))) (.fork (.fork (.fork (.leaf 39461 12176) (.leaf 39499 0)) (.fork (.leaf 39503 0) (.leaf 39509 7670))) (.fork (.fork (.leaf 39511 0) (.leaf 39521 4360)) (.fork (.leaf 39541 14353) (.leaf 39551 0))))))))) (.fork (.band 39563 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 39563 0) (.leaf 39569 17048)) (.fork (.leaf 39581 6041) (.leaf 39607 0))) (.fork (.fork (.leaf 39619 0) (.leaf 39623 0)) (.fork (.leaf 39631 0) (.leaf 39659 0)))) (.fork (.fork (.fork (.leaf 39667 0) (.leaf 39671 0)) (.fork (.leaf 39679 0) (.leaf 39703 0))) (.fork (.fork (.leaf 39709 9272) (.leaf 39719 0)) (.fork (.leaf 39727 0) (.leaf 39733 8629)))))
    (.fork (.fork (.fork (.fork (.leaf 39749 5561) (.leaf 39761 9691)) (.fork (.leaf 39769 6748) (.leaf 39779 0))) (.fork (.fork (.leaf 39791 0) (.leaf 39799 0)) (.fork (.leaf 39821 16976) (.leaf 39827 0)))) (.fork (.fork (.fork (.leaf 39829 19110) (.leaf 39839 0)) (.fork (.leaf 39841 7057) (.leaf 39847 0))) (.fork (.fork (.leaf 39857 17425) (.leaf 39863 0)) (.fork (.leaf 39869 1706) (.leaf 39877 720))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 39883 0) (.leaf 39887 0)) (.fork (.leaf 39901 4118) (.leaf 39929 14772))) (.fork (.fork (.leaf 39937 1019) (.leaf 39953 5382)) (.fork (.leaf 39971 0) (.leaf 39979 0)))) (.fork (.fork (.fork (.leaf 39983 0) (.leaf 39989 9817)) (.fork (.leaf 40009 13403) (.leaf 40013 12532))) (.fork (.fork (.leaf 40031 0) (.leaf 40037 19606)) (.fork (.leaf 40039 0) (.leaf 40063 0)))))
    (.fork (.fork (.fork (.fork (.leaf 40087 0) (.leaf 40093 2283)) (.fork (.leaf 40099 0) (.leaf 40111 0))) (.fork (.fork (.leaf 40123 0) (.leaf 40127 0)) (.fork (.leaf 40129 15456) (.leaf 40151 0)))) (.fork (.fork (.fork (.leaf 40153 2791) (.leaf 40163 0)) (.fork (.leaf 40169 15465) (.leaf 40177 11710))) (.fork (.fork (.leaf 40189 14201) (.leaf 40193 1169)) (.fork (.leaf 40213 6373) (.leaf 40231 0)))))))) (.fork (.band 40237 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 40237 3941) (.leaf 40241 10311)) (.fork (.leaf 40253 11647) (.leaf 40277 4655))) (.fork (.fork (.leaf 40283 0) (.leaf 40289 9468)) (.fork (.leaf 40343 0) (.leaf 40351 0)))) (.fork (.fork (.fork (.leaf 40357 9697) (.leaf 40361 4238)) (.fork (.leaf 40387 0) (.leaf 40423 0))) (.fork (.fork (.leaf 40427 0) (.leaf 40429 3471)) (.fork (.leaf 40433 19854) (.leaf 40459 0)))))
    (.fork (.fork (.fork (.fork (.leaf 40471 0) (.leaf 40483 0)) (.fork (.leaf 40487 0) (.leaf 40493 7205))) (.fork (.fork (.leaf 40499 0) (.leaf 40507 0)) (.fork (.leaf 40519 0) (.leaf 40529 17630)))) (.fork (.fork (.fork (.leaf 40531 0) (.leaf 40543 0)) (.fork (.leaf 40559 0) (.leaf 40577 637))) (.fork (.fork (.leaf 40583 0) (.leaf 40591 0)) (.fork (.leaf 40597 8685) (.leaf 40609 18179))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 40627 0) (.leaf 40637 5846)) (.fork (.leaf 40639 0) (.leaf 40693 5143))) (.fork (.fork (.leaf 40697 6283) (.leaf 40699 0)) (.fork (.leaf 40709 3430) (.leaf 40739 0)))) (.fork (.fork (.fork (.leaf 40751 0) (.leaf 40759 0)) (.fork (.leaf 40763 0) (.leaf 40771 0))) (.fork (.fork (.leaf 40787 0) (.leaf 40801 2030)) (.fork (.leaf 40813 13537) (.leaf 40819 0)))))
    (.fork (.fork (.fork (.fork (.leaf 40823 0) (.leaf 40829 16372)) (.fork (.leaf 40841 14090) (.leaf 40847 0))) (.fork (.fork (.leaf 40849 15662) (.leaf 40853 5865)) (.fork (.leaf 40867 0) (.leaf 40879 0)))) (.fork (.fork (.fork (.leaf 40883 0) (.leaf 40897 19318)) (.fork (.leaf 40903 0) (.leaf 40927 0))) (.fork (.fork (.leaf 40933 12950) (.leaf 40939 0)) (.fork (.leaf 40949 19478) (.leaf 40961 14541)))))))) (.band 40973 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 40973 6288) (.leaf 40993 13421)) (.fork (.leaf 41011 0) (.leaf 41017 15277))) (.fork (.fork (.leaf 41023 0) (.leaf 41039 0)) (.fork (.leaf 41047 0) (.leaf 41051 0)))) (.fork (.fork (.fork (.leaf 41057 12767) (.leaf 41077 17371)) (.fork (.leaf 41081 2902) (.leaf 41113 16278))) (.fork (.fork (.leaf 41117 4875) (.leaf 41131 0)) (.fork (.leaf 41141 19704) (.leaf 41143 0)))))
    (.fork (.fork (.fork (.fork (.leaf 41149 1745) (.leaf 41161 19842)) (.fork (.leaf 41177 14271) (.leaf 41179 0))) (.fork (.fork (.leaf 41183 0) (.leaf 41189 13634)) (.fork (.leaf 41201 1035) (.leaf 41203 0)))) (.fork (.fork (.fork (.leaf 41213 20505) (.leaf 41221 11882)) (.fork (.leaf 41227 0) (.leaf 41231 0))) (.fork (.fork (.leaf 41233 11716) (.leaf 41243 0)) (.fork (.leaf 41257 15903) (.leaf 41263 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 41269 6327) (.leaf 41281 2455)) (.fork (.leaf 41299 0) (.leaf 41333 16165))) (.fork (.fork (.leaf 41341 3384) (.leaf 41351 0)) (.fork (.leaf 41357 7461) (.leaf 41381 6500)))) (.fork (.fork (.fork (.leaf 41387 0) (.leaf 41389 7853)) (.fork (.leaf 41399 0) (.leaf 41411 0))) (.fork (.fork (.leaf 41413 12340) (.leaf 41443 0)) (.fork (.leaf 41453 1018) (.leaf 41467 0)))))
    (.fork (.fork (.fork (.fork (.leaf 41479 0) (.leaf 41491 0)) (.fork (.leaf 41507 0) (.leaf 41513 15172))) (.fork (.fork (.leaf 41519 0) (.leaf 41521 8512)) (.fork (.leaf 41539 0) (.leaf 41543 0)))) (.fork (.fork (.fork (.leaf 41549 16938) (.leaf 41579 0)) (.fork (.leaf 41593 1924) (.leaf 41597 11950))) (.fork (.fork (.leaf 41603 0) (.leaf 41609 14553)) (.fork (.leaf 41611 0) (.leaf 41617 204)))))))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.band 41621 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 41621 15973) (.leaf 41627 0)) (.fork (.leaf 41641 8369) (.leaf 41647 0))) (.fork (.fork (.leaf 41651 0) (.leaf 41659 0)) (.fork (.leaf 41669 736) (.leaf 41681 8128)))) (.fork (.fork (.fork (.leaf 41687 0) (.leaf 41719 0)) (.fork (.leaf 41729 16430) (.leaf 41737 7570))) (.fork (.fork (.leaf 41759 0) (.leaf 41761 289)) (.fork (.leaf 41771 0) (.leaf 41777 7039)))))
    (.fork (.fork (.fork (.fork (.leaf 41801 9257) (.leaf 41809 3019)) (.fork (.leaf 41813 18779) (.leaf 41843 0))) (.fork (.fork (.leaf 41849 19460) (.leaf 41851 0)) (.fork (.leaf 41863 0) (.leaf 41879 0)))) (.fork (.fork (.fork (.leaf 41887 0) (.leaf 41893 10162)) (.fork (.leaf 41897 19880) (.leaf 41903 0))) (.fork (.fork (.leaf 41911 0) (.leaf 41927 0)) (.fork (.leaf 41941 19882) (.leaf 41947 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 41953 458) (.leaf 41957 17574)) (.fork (.leaf 41959 0) (.leaf 41969 18602))) (.fork (.fork (.leaf 41981 15979) (.leaf 41983 0)) (.fork (.leaf 41999 0) (.leaf 42013 15065)))) (.fork (.fork (.fork (.leaf 42017 12679) (.leaf 42019 0)) (.fork (.leaf 42023 0) (.leaf 42043 0))) (.fork (.fork (.leaf 42061 6976) (.leaf 42071 0)) (.fork (.leaf 42073 11792) (.leaf 42083 0)))))
    (.fork (.fork (.fork (.fork (.leaf 42089 15809) (.leaf 42101 846)) (.fork (.leaf 42131 0) (.leaf 42139 0))) (.fork (.fork (.leaf 42157 20110) (.leaf 42169 3497)) (.fork (.leaf 42179 0) (.leaf 42181 2919)))) (.fork (.fork (.fork (.leaf 42187 0) (.leaf 42193 15603)) (.fork (.leaf 42197 14997) (.leaf 42209 3588))) (.fork (.fork (.leaf 42221 9062) (.leaf 42223 0)) (.fork (.leaf 42227 0) (.leaf 42239 0)))))))) (.band 42257 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 42257 20575) (.leaf 42281 13200)) (.fork (.leaf 42283 0) (.leaf 42293 4515))) (.fork (.fork (.leaf 42299 0) (.leaf 42307 0)) (.fork (.leaf 42323 0) (.leaf 42331 0)))) (.fork (.fork (.fork (.leaf 42337 6740) (.leaf 42349 11775)) (.fork (.leaf 42359 0) (.leaf 42373 9677))) (.fork (.fork (.leaf 42379 0) (.leaf 42391 0)) (.fork (.leaf 42397 9834) (.leaf 42403 0)))))
    (.fork (.fork (.fork (.fork (.leaf 42407 0) (.leaf 42409 4951)) (.fork (.leaf 42433 14731) (.leaf 42437 206))) (.fork (.fork (.leaf 42443 0) (.leaf 42451 0)) (.fork (.leaf 42457 1457) (.leaf 42461 8451)))) (.fork (.fork (.fork (.leaf 42463 0) (.leaf 42467 0)) (.fork (.leaf 42473 4173) (.leaf 42487 0))) (.fork (.fork (.leaf 42491 0) (.leaf 42499 0)) (.fork (.leaf 42509 5806) (.leaf 42533 3506))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 42557 15494) (.leaf 42569 16529)) (.fork (.leaf 42571 0) (.leaf 42577 16488))) (.fork (.fork (.leaf 42589 19291) (.leaf 42611 0)) (.fork (.leaf 42641 653) (.leaf 42643 0)))) (.fork (.fork (.fork (.leaf 42649 9405) (.leaf 42667 0)) (.fork (.leaf 42677 9019) (.leaf 42683 0))) (.fork (.fork (.leaf 42689 462) (.leaf 42697 6992)) (.fork (.leaf 42701 14789) (.leaf 42703 0)))))
    (.fork (.fork (.fork (.fork (.leaf 42709 9357) (.leaf 42719 0)) (.fork (.leaf 42727 0) (.leaf 42737 6872))) (.fork (.fork (.leaf 42743 0) (.leaf 42751 0)) (.fork (.leaf 42767 0) (.leaf 42773 6660)))) (.fork (.fork (.fork (.leaf 42787 0) (.leaf 42793 1114)) (.fork (.leaf 42797 13504) (.leaf 42821 6916))) (.fork (.fork (.leaf 42829 1908) (.leaf 42839 0)) (.fork (.leaf 42841 7350) (.leaf 42853 21323))))))))) (.fork (.band 42859 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 42859 0) (.leaf 42863 0)) (.fork (.leaf 42899 0) (.leaf 42901 854))) (.fork (.fork (.leaf 42923 0) (.leaf 42929 14212)) (.fork (.leaf 42937 8646) (.leaf 42943 0)))) (.fork (.fork (.fork (.leaf 42953 3690) (.leaf 42961 17541)) (.fork (.leaf 42967 0) (.leaf 42979 0))) (.fork (.fork (.leaf 42989 19684) (.leaf 43003 0)) (.fork (.leaf 43013 9156) (.leaf 43019 0)))))
    (.fork (.fork (.fork (.fork (.leaf 43037 11457) (.leaf 43049 6720)) (.fork (.leaf 43051 0) (.leaf 43063 0))) (.fork (.fork (.leaf 43067 0) (.leaf 43093 6594)) (.fork (.leaf 43103 0) (.leaf 43117 2509)))) (.fork (.fork (.fork (.leaf 43133 1211) (.leaf 43151 0)) (.fork (.leaf 43159 0) (.leaf 43177 15641))) (.fork (.fork (.leaf 43189 15035) (.leaf 43201 13677)) (.fork (.leaf 43207 0) (.leaf 43223 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 43237 19036) (.leaf 43261 16725)) (.fork (.leaf 43271 0) (.leaf 43283 0))) (.fork (.fork (.leaf 43291 0) (.leaf 43313 18533)) (.fork (.leaf 43319 0) (.leaf 43321 15638)))) (.fork (.fork (.fork (.leaf 43331 0) (.leaf 43391 0)) (.fork (.leaf 43397 19592) (.leaf 43399 0))) (.fork (.fork (.leaf 43403 0) (.leaf 43411 0)) (.fork (.leaf 43427 0) (.leaf 43441 18551)))))
    (.fork (.fork (.fork (.fork (.leaf 43451 0) (.leaf 43457 15299)) (.fork (.leaf 43481 13262) (.leaf 43487 0))) (.fork (.fork (.leaf 43499 0) (.leaf 43517 14604)) (.fork (.leaf 43541 15112) (.leaf 43543 0)))) (.fork (.fork (.fork (.leaf 43573 3988) (.leaf 43577 11315)) (.fork (.leaf 43579 0) (.leaf 43591 0))) (.fork (.fork (.leaf 43597 20099) (.leaf 43607 0)) (.fork (.leaf 43609 15330) (.leaf 43613 13170)))))))) (.band 43627 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 43627 0) (.leaf 43633 7799)) (.fork (.leaf 43649 9273) (.leaf 43651 0))) (.fork (.fork (.leaf 43661 11233) (.leaf 43669 19076)) (.fork (.leaf 43691 0) (.leaf 43711 0)))) (.fork (.fork (.fork (.leaf 43717 7321) (.leaf 43721 12898)) (.fork (.leaf 43753 8432) (.leaf 43759 0))) (.fork (.fork (.leaf 43777 20924) (.leaf 43781 4399)) (.fork (.leaf 43783 0) (.leaf 43787 0)))))
    (.fork (.fork (.fork (.fork (.leaf 43789 17729) (.leaf 43793 1895)) (.fork (.leaf 43801 13253) (.leaf 43853 5576))) (.fork (.fork (.leaf 43867 0) (.leaf 43889 5275)) (.fork (.leaf 43891 0) (.leaf 43913 17738)))) (.fork (.fork (.fork (.leaf 43933 18169) (.leaf 43943 0)) (.fork (.leaf 43951 0) (.leaf 43961 3002))) (.fork (.fork (.leaf 43963 0) (.leaf 43969 16049)) (.fork (.leaf 43973 9114) (.leaf 43987 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 43991 0) (.leaf 43997 17016)) (.fork (.leaf 44017 5394) (.leaf 44021 18303))) (.fork (.fork (.leaf 44027 0) (.leaf 44029 12172)) (.fork (.leaf 44041 18201) (.leaf 44053 8505)))) (.fork (.fork (.fork (.leaf 44059 0) (.leaf 44071 0)) (.fork (.leaf 44087 0) (.leaf 44089 14007))) (.fork (.fork (.leaf 44101 210) (.leaf 44111 0)) (.fork (.leaf 44119 0) (.leaf 44123 0)))))
    (.fork (.fork (.fork (.fork (.leaf 44129 18870) (.leaf 44131 0)) (.fork (.leaf 44159 0) (.leaf 44171 0))) (.fork (.fork (.leaf 44179 0) (.leaf 44189 3422)) (.fork (.leaf 44201 18835) (.leaf 44203 0)))) (.fork (.fork (.fork (.leaf 44207 0) (.leaf 44221 4001)) (.fork (.leaf 44249 10429) (.leaf 44257 12917))) (.fork (.fork (.leaf 44263 0) (.leaf 44267 0)) (.fork (.leaf 44269 20448) (.leaf 44273 7954)))))))))) (.fork (.fork (.band 44279 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 44279 0) (.leaf 44281 17467)) (.fork (.leaf 44293 10485) (.leaf 44351 0))) (.fork (.fork (.leaf 44357 1698) (.leaf 44371 0)) (.fork (.leaf 44381 16584) (.leaf 44383 0)))) (.fork (.fork (.fork (.leaf 44389 7821) (.leaf 44417 16002)) (.fork (.leaf 44449 18896) (.leaf 44453 15734))) (.fork (.fork (.leaf 44483 0) (.leaf 44491 0)) (.fork (.leaf 44497 4870) (.leaf 44501 12076)))))
    (.fork (.fork (.fork (.fork (.leaf 44507 0) (.leaf 44519 0)) (.fork (.leaf 44531 0) (.leaf 44533 4273))) (.fork (.fork (.leaf 44537 11187) (.leaf 44543 0)) (.fork (.leaf 44549 10947) (.leaf 44563 0)))) (.fork (.fork (.fork (.leaf 44579 0) (.leaf 44587 0)) (.fork (.leaf 44617 10436) (.leaf 44621 4441))) (.fork (.fork (.leaf 44623 0) (.leaf 44633 9656)) (.fork (.leaf 44641 19476) (.leaf 44647 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 44651 0) (.leaf 44657 15265)) (.fork (.leaf 44683 0) (.leaf 44687 0))) (.fork (.fork (.leaf 44699 0) (.leaf 44701 299)) (.fork (.leaf 44711 0) (.leaf 44729 14619)))) (.fork (.fork (.fork (.leaf 44741 4938) (.leaf 44753 7380)) (.fork (.leaf 44771 0) (.leaf 44773 20613))) (.fork (.fork (.leaf 44777 14006) (.leaf 44789 2413)) (.fork (.leaf 44797 8429) (.leaf 44809 9712)))))
    (.fork (.fork (.fork (.fork (.leaf 44819 0) (.leaf 44839 0)) (.fork (.leaf 44843 0) (.leaf 44851 0))) (.fork (.fork (.leaf 44867 0) (.leaf 44879 0)) (.fork (.leaf 44887 0) (.leaf 44893 10938)))) (.fork (.fork (.fork (.leaf 44909 16400) (.leaf 44917 5938)) (.fork (.leaf 44927 0) (.leaf 44939 0))) (.fork (.fork (.leaf 44953 15055) (.leaf 44959 0)) (.fork (.leaf 44963 0) (.leaf 44971 0)))))))) (.band 44983 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 44983 0) (.leaf 44987 0)) (.fork (.leaf 45007 0) (.leaf 45013 3613))) (.fork (.fork (.leaf 45053 7990) (.leaf 45061 13089)) (.fork (.leaf 45077 17668) (.leaf 45083 0)))) (.fork (.fork (.fork (.leaf 45119 0) (.leaf 45121 4678)) (.fork (.leaf 45127 0) (.leaf 45131 0))) (.fork (.fork (.leaf 45137 18208) (.leaf 45139 0)) (.fork (.leaf 45161 2423) (.leaf 45179 0)))))
    (.fork (.fork (.fork (.fork (.leaf 45181 4382) (.leaf 45191 0)) (.fork (.leaf 45197 15637) (.leaf 45233 5334))) (.fork (.fork (.leaf 45247 0) (.leaf 45259 0)) (.fork (.leaf 45263 0) (.leaf 45281 10183)))) (.fork (.fork (.fork (.leaf 45289 8056) (.leaf 45293 673)) (.fork (.leaf 45307 0) (.leaf 45317 14947))) (.fork (.fork (.leaf 45319 0) (.leaf 45329 14279)) (.fork (.leaf 45337 21557) (.leaf 45341 20185))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 45343 0) (.leaf 45361 20646)) (.fork (.leaf 45377 12541) (.leaf 45389 11735))) (.fork (.fork (.leaf 45403 0) (.leaf 45413 6035)) (.fork (.leaf 45427 0) (.leaf 45433 17064)))) (.fork (.fork (.fork (.leaf 45439 0) (.leaf 45481 16772)) (.fork (.leaf 45491 0) (.leaf 45497 13726))) (.fork (.fork (.leaf 45503 0) (.leaf 45523 0)) (.fork (.leaf 45533 2774) (.leaf 45541 7768)))))
    (.fork (.fork (.fork (.fork (.leaf 45553 880) (.leaf 45557 19961)) (.fork (.leaf 45569 3654) (.leaf 45587 0))) (.fork (.fork (.leaf 45589 1245) (.leaf 45599 0)) (.fork (.leaf 45613 3637) (.leaf 45631 0)))) (.fork (.fork (.fork (.leaf 45641 19328) (.leaf 45659 0)) (.fork (.leaf 45667 0) (.leaf 45673 11849))) (.fork (.fork (.leaf 45677 6711) (.leaf 45691 0)) (.fork (.leaf 45697 478) (.leaf 45707 0))))))))) (.fork (.band 45737 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 45737 6712) (.leaf 45751 0)) (.fork (.leaf 45757 6825) (.leaf 45763 0))) (.fork (.fork (.leaf 45767 0) (.leaf 45779 0)) (.fork (.leaf 45817 8903) (.leaf 45821 9207)))) (.fork (.fork (.fork (.leaf 45823 0) (.leaf 45827 0)) (.fork (.leaf 45833 677) (.leaf 45841 20449))) (.fork (.fork (.leaf 45853 6243) (.leaf 45863 0)) (.fork (.leaf 45869 9621) (.leaf 45887 0)))))
    (.fork (.fork (.fork (.fork (.leaf 45893 7312) (.leaf 45943 0)) (.fork (.leaf 45949 18161) (.leaf 45953 17844))) (.fork (.fork (.leaf 45959 0) (.leaf 45971 0)) (.fork (.leaf 45979 0) (.leaf 45989 21249)))) (.fork (.fork (.fork (.leaf 46021 12258) (.leaf 46027 0)) (.fork (.leaf 46049 13526) (.leaf 46051 0))) (.fork (.fork (.leaf 46061 16527) (.leaf 46073 11297)) (.fork (.leaf 46091 0) (.leaf 46093 7217))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 46099 0) (.leaf 46103 0)) (.fork (.leaf 46133 18956) (.leaf 46141 6745))) (.fork (.fork (.leaf 46147 0) (.leaf 46153 8234)) (.fork (.leaf 46171 0) (.leaf 46181 10164)))) (.fork (.fork (.fork (.leaf 46183 0) (.leaf 46187 0)) (.fork (.leaf 46199 0) (.leaf 46219 0))) (.fork (.fork (.leaf 46229 23007) (.leaf 46237 11019)) (.fork (.leaf 46261 7746) (.leaf 46271 0)))))
    (.fork (.fork (.fork (.fork (.leaf 46273 22896) (.leaf 46279 0)) (.fork (.leaf 46301 19252) (.leaf 46307 0))) (.fork (.fork (.leaf 46309 14775) (.leaf 46327 0)) (.fork (.leaf 46337 2601) (.leaf 46349 4838)))) (.fork (.fork (.fork (.leaf 46351 0) (.leaf 46381 13349)) (.fork (.leaf 46399 0) (.leaf 46411 0))) (.fork (.fork (.leaf 46439 0) (.leaf 46441 22832)) (.fork (.leaf 46447 0) (.leaf 46451 0)))))))) (.band 46457 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 46457 5284) (.leaf 46471 0)) (.fork (.leaf 46477 7247) (.leaf 46489 12635))) (.fork (.fork (.leaf 46499 0) (.leaf 46507 0)) (.fork (.leaf 46511 0) (.leaf 46523 0)))) (.fork (.fork (.fork (.leaf 46549 2598) (.leaf 46559 0)) (.fork (.leaf 46567 0) (.leaf 46573 12674))) (.fork (.fork (.leaf 46589 6304) (.leaf 46591 0)) (.fork (.leaf 46601 18269) (.leaf 46619 0)))))
    (.fork (.fork (.fork (.fork (.leaf 46633 17705) (.leaf 46639 0)) (.fork (.leaf 46643 0) (.leaf 46649 683))) (.fork (.fork (.leaf 46663 0) (.leaf 46679 0)) (.fork (.leaf 46681 9293) (.leaf 46687 0)))) (.fork (.fork (.fork (.leaf 46691 0) (.leaf 46703 0)) (.fork (.leaf 46723 0) (.leaf 46727 0))) (.fork (.fork (.leaf 46747 0) (.leaf 46751 0)) (.fork (.leaf 46757 15076) (.leaf 46769 9606))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 46771 0) (.leaf 46807 0)) (.fork (.leaf 46811 0) (.leaf 46817 12544))) (.fork (.fork (.leaf 46819 0) (.leaf 46829 1082)) (.fork (.leaf 46831 0) (.leaf 46853 15779)))) (.fork (.fork (.fork (.leaf 46861 13458) (.leaf 46867 0)) (.fork (.leaf 46877 12142) (.leaf 46889 12426))) (.fork (.fork (.leaf 46901 19851) (.leaf 46919 0)) (.fork (.leaf 46933 6463) (.leaf 46957 10187)))))
    (.fork (.fork (.fork (.fork (.leaf 46993 18181) (.leaf 46997 19129)) (.fork (.leaf 47017 19808) (.leaf 47041 15941))) (.fork (.fork (.leaf 47051 0) (.leaf 47057 11417)) (.fork (.leaf 47059 0) (.leaf 47087 0)))) (.fork (.fork (.fork (.leaf 47093 23438) (.leaf 47111 0)) (.fork (.leaf 47119 0) (.leaf 47123 0))) (.fork (.fork (.leaf 47129 15812) (.leaf 47137 9366)) (.fork (.leaf 47143 0) (.leaf 47147 0)))))))))))
    (.fork (.fork (.fork (.band 47149 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 47149 13515) (.leaf 47161 23189)) (.fork (.leaf 47189 14135) (.leaf 47207 0))) (.fork (.fork (.leaf 47221 21952) (.leaf 47237 12617)) (.fork (.leaf 47251 0) (.leaf 47269 5543)))) (.fork (.fork (.fork (.leaf 47279 0) (.leaf 47287 0)) (.fork (.leaf 47293 3029) (.leaf 47297 22286))) (.fork (.fork (.leaf 47303 0) (.leaf 47309 12491)) (.fork (.leaf 47317 2432) (.leaf 47339 0)))))
    (.fork (.fork (.fork (.fork (.leaf 47351 0) (.leaf 47353 10402)) (.fork (.leaf 47363 0) (.leaf 47381 4187))) (.fork (.fork (.leaf 47387 0) (.leaf 47389 12349)) (.fork (.leaf 47407 0) (.leaf 47417 3443)))) (.fork (.fork (.fork (.leaf 47419 0) (.leaf 47431 0)) (.fork (.leaf 47441 7988) (.leaf 47459 0))) (.fork (.fork (.leaf 47491 0) (.leaf 47497 14733)) (.fork (.leaf 47501 8342) (.leaf 47507 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 47513 1271) (.leaf 47521 1326)) (.fork (.leaf 47527 0) (.leaf 47533 15917))) (.fork (.fork (.leaf 47543 0) (.leaf 47563 0)) (.fork (.leaf 47569 5470) (.leaf 47581 20165)))) (.fork (.fork (.fork (.leaf 47591 0) (.leaf 47599 0)) (.fork (.leaf 47609 7739) (.leaf 47623 0))) (.fork (.fork (.leaf 47629 488) (.leaf 47639 0)) (.fork (.leaf 47653 17284) (.leaf 47657 11067)))))
    (.fork (.fork (.fork (.fork (.leaf 47659 0) (.leaf 47681 15207)) (.fork (.leaf 47699 0) (.leaf 47701 10068))) (.fork (.fork (.leaf 47711 0) (.leaf 47713 17521)) (.fork (.leaf 47717 2249) (.leaf 47737 12284)))) (.fork (.fork (.fork (.leaf 47741 309) (.leaf 47743 0)) (.fork (.leaf 47777 11201) (.leaf 47779 0))) (.fork (.fork (.leaf 47791 0) (.leaf 47797 1665)) (.fork (.leaf 47807 0) (.leaf 47809 21958)))))))) (.band 47819 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 47819 0) (.leaf 47837 18000)) (.fork (.leaf 47843 0) (.leaf 47857 7272))) (.fork (.fork (.leaf 47869 22024) (.leaf 47881 8202)) (.fork (.leaf 47903 0) (.leaf 47911 0)))) (.fork (.fork (.fork (.leaf 47917 7227) (.leaf 47933 12278)) (.fork (.leaf 47939 0) (.leaf 47947 0))) (.fork (.fork (.leaf 47951 0) (.leaf 47963 0)) (.fork (.leaf 47969 6109) (.leaf 47977 12049)))))
    (.fork (.fork (.fork (.fork (.leaf 47981 15405) (.leaf 48017 4437)) (.fork (.leaf 48023 0) (.leaf 48029 4518))) (.fork (.fork (.leaf 48049 15651) (.leaf 48073 19410)) (.fork (.leaf 48079 0) (.leaf 48091 0)))) (.fork (.fork (.fork (.leaf 48109 21590) (.leaf 48119 0)) (.fork (.leaf 48121 23262) (.leaf 48131 0))) (.fork (.fork (.leaf 48157 10335) (.leaf 48163 0)) (.fork (.leaf 48179 0) (.leaf 48187 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 48193 21141) (.leaf 48197 18693)) (.fork (.leaf 48221 3121) (.leaf 48239 0))) (.fork (.fork (.leaf 48247 0) (.leaf 48259 0)) (.fork (.leaf 48271 0) (.leaf 48281 2655)))) (.fork (.fork (.fork (.leaf 48299 0) (.leaf 48311 0)) (.fork (.leaf 48313 15350) (.leaf 48337 17679))) (.fork (.fork (.leaf 48341 3148) (.leaf 48353 16587)) (.fork (.leaf 48371 0) (.leaf 48383 0)))))
    (.fork (.fork (.fork (.fork (.leaf 48397 4749) (.leaf 48407 0)) (.fork (.leaf 48409 16063) (.leaf 48413 492))) (.fork (.fork (.leaf 48437 8762) (.leaf 48449 13874)) (.fork (.leaf 48463 0) (.leaf 48473 22600)))) (.fork (.fork (.fork (.leaf 48479 0) (.leaf 48481 10798)) (.fork (.leaf 48487 0) (.leaf 48491 0))) (.fork (.fork (.leaf 48497 19240) (.leaf 48523 0)) (.fork (.leaf 48527 0) (.leaf 48533 8946))))))))) (.fork (.band 48539 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 48539 0) (.leaf 48541 7648)) (.fork (.leaf 48563 0) (.leaf 48571 0))) (.fork (.fork (.leaf 48589 10875) (.leaf 48593 13316)) (.fork (.leaf 48611 0) (.leaf 48619 0)))) (.fork (.fork (.fork (.leaf 48623 0) (.leaf 48647 0)) (.fork (.leaf 48649 10460) (.leaf 48661 21320))) (.fork (.fork (.leaf 48673 13616) (.leaf 48677 17250)) (.fork (.leaf 48679 0) (.leaf 48731 0)))))
    (.fork (.fork (.fork (.fork (.leaf 48733 2517) (.leaf 48751 0)) (.fork (.leaf 48757 6554) (.leaf 48761 17953))) (.fork (.fork (.leaf 48767 0) (.leaf 48779 0)) (.fork (.leaf 48781 11764) (.leaf 48787 0)))) (.fork (.fork (.fork (.leaf 48799 0) (.leaf 48809 16105)) (.fork (.leaf 48817 20851) (.leaf 48821 7985))) (.fork (.fork (.leaf 48823 0) (.leaf 48847 0)) (.fork (.leaf 48857 12159) (.leaf 48859 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 48869 9516) (.leaf 48871 0)) (.fork (.leaf 48883 0) (.leaf 48889 14338))) (.fork (.fork (.leaf 48907 0) (.leaf 48947 0)) (.fork (.leaf 48953 7234) (.leaf 48973 23778)))) (.fork (.fork (.fork (.leaf 48989 16434) (.leaf 48991 0)) (.fork (.leaf 49003 0) (.leaf 49009 7046))) (.fork (.fork (.leaf 49019 0) (.leaf 49031 0)) (.fork (.leaf 49033 11736) (.leaf 49037 17529)))))
    (.fork (.fork (.fork (.fork (.leaf 49043 0) (.leaf 49057 22030)) (.fork (.leaf 49069 7525) (.leaf 49081 14605))) (.fork (.fork (.leaf 49103 0) (.leaf 49109 12477)) (.fork (.leaf 49117 13008) (.leaf 49121 2527)))) (.fork (.fork (.fork (.leaf 49123 0) (.leaf 49139 0)) (.fork (.leaf 49157 11290) (.leaf 49169 17395))) (.fork (.fork (.leaf 49171 0) (.leaf 49177 11448)) (.fork (.leaf 49193 6386) (.leaf 49199 0)))))))) (.band 49201 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 49201 20408) (.leaf 49207 0)) (.fork (.leaf 49211 0) (.leaf 49223 0))) (.fork (.fork (.leaf 49253 11636) (.leaf 49261 11620)) (.fork (.leaf 49277 6678) (.leaf 49279 0)))) (.fork (.fork (.fork (.leaf 49297 7875) (.leaf 49307 0)) (.fork (.leaf 49331 0) (.leaf 49333 21111))) (.fork (.fork (.leaf 49339 0) (.leaf 49363 0)) (.fork (.leaf 49367 0) (.leaf 49369 17689)))))
    (.fork (.fork (.fork (.fork (.leaf 49391 0) (.leaf 49393 23672)) (.fork (.leaf 49409 8152) (.leaf 49411 0))) (.fork (.fork (.leaf 49417 10286) (.leaf 49429 5414)) (.fork (.leaf 49433 4430) (.leaf 49451 0)))) (.fork (.fork (.fork (.leaf 49459 0) (.leaf 49463 0)) (.fork (.leaf 49477 16060) (.leaf 49481 14252))) (.fork (.fork (.leaf 49499 0) (.leaf 49523 0)) (.fork (.leaf 49529 6013) (.leaf 49531 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 49537 13356) (.leaf 49547 0)) (.fork (.leaf 49549 14319) (.leaf 49559 0))) (.fork (.fork (.leaf 49597 1426) (.leaf 49603 0)) (.fork (.leaf 49613 315) (.leaf 49627 0)))) (.fork (.fork (.fork (.leaf 49633 4394) (.leaf 49639 0)) (.fork (.leaf 49663 0) (.leaf 49667 0))) (.fork (.fork (.leaf 49669 14758) (.leaf 49681 12650)) (.fork (.leaf 49697 19090) (.leaf 49711 0)))))
    (.fork (.fork (.fork (.fork (.leaf 49727 0) (.leaf 49739 0)) (.fork (.leaf 49741 18231) (.leaf 49747 0))) (.fork (.fork (.leaf 49757 11689) (.leaf 49783 0)) (.fork (.leaf 49787 0) (.leaf 49789 3406)))) (.fork (.fork (.fork (.leaf 49801 24651) (.leaf 49807 0)) (.fork (.leaf 49811 0) (.leaf 49823 0))) (.fork (.fork (.leaf 49831 0) (.leaf 49843 0)) (.fork (.leaf 49853 6131) (.leaf 49871 0)))))))))) (.fork (.fork (.band 49877 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 49877 6492) (.leaf 49891 0)) (.fork (.leaf 49919 0) (.leaf 49921 17926))) (.fork (.fork (.leaf 49927 0) (.leaf 49937 7320)) (.fork (.leaf 49939 0) (.leaf 49943 0)))) (.fork (.fork (.fork (.leaf 49957 1802) (.leaf 49991 0)) (.fork (.leaf 49993 11031) (.leaf 49999 0))) (.fork (.fork (.leaf 50021 18466) (.leaf 50023 0)) (.fork (.leaf 50033 24143) (.leaf 50047 0)))))
    (.fork (.fork (.fork (.fork (.leaf 50051 0) (.leaf 50053 13916)) (.fork (.leaf 50069 12110) (.leaf 50077 22866))) (.fork (.fork (.leaf 50087 0) (.leaf 50093 19401)) (.fork (.leaf 50101 18687) (.leaf 50111 0)))) (.fork (.fork (.fork (.leaf 50119 0) (.leaf 50123 0)) (.fork (.leaf 50129 17534) (.leaf 50131 0))) (.fork (.fork (.leaf 50147 0) (.leaf 50153 1206)) (.fork (.leaf 50159 0) (.leaf 50177 224))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 50207 0) (.leaf 50221 16471)) (.fork (.leaf 50227 0) (.leaf 50231 0))) (.fork (.fork (.leaf 50261 24073) (.leaf 50263 0)) (.fork (.leaf 50273 14465) (.leaf 50287 0)))) (.fork (.fork (.fork (.leaf 50291 0) (.leaf 50311 0)) (.fork (.leaf 50321 19660) (.leaf 50329 11590))) (.fork (.fork (.leaf 50333 8543) (.leaf 50341 24212)) (.fork (.leaf 50359 0) (.leaf 50363 0)))))
    (.fork (.fork (.fork (.fork (.leaf 50377 19824) (.leaf 50383 0)) (.fork (.leaf 50387 0) (.leaf 50411 0))) (.fork (.fork (.leaf 50417 11148) (.leaf 50423 0)) (.fork (.leaf 50441 23965) (.leaf 50459 0)))) (.fork (.fork (.fork (.leaf 50461 21198) (.leaf 50497 23877)) (.fork (.leaf 50503 0) (.leaf 50513 1812))) (.fork (.fork (.leaf 50527 0) (.leaf 50539 0)) (.fork (.leaf 50543 0) (.leaf 50549 24811)))))))) (.band 50551 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 50551 0) (.leaf 50581 23761)) (.fork (.leaf 50587 0) (.leaf 50591 0))) (.fork (.fork (.leaf 50593 9776) (.leaf 50599 0)) (.fork (.leaf 50627 0) (.leaf 50647 0)))) (.fork (.fork (.fork (.leaf 50651 0) (.leaf 50671 0)) (.fork (.leaf 50683 0) (.leaf 50707 0))) (.fork (.fork (.leaf 50723 0) (.leaf 50741 2937)) (.fork (.leaf 50753 1593) (.leaf 50767 0)))))
    (.fork (.fork (.fork (.fork (.leaf 50773 15139) (.leaf 50777 1149)) (.fork (.leaf 50789 15381) (.leaf 50821 3614))) (.fork (.fork (.leaf 50833 13441) (.leaf 50839 0)) (.fork (.leaf 50849 23178) (.leaf 50857 1444)))) (.fork (.fork (.fork (.leaf 50867 0) (.leaf 50873 2640)) (.fork (.leaf 50891 0) (.leaf 50893 20421))) (.fork (.fork (.leaf 50909 19899) (.leaf 50923 0)) (.fork (.leaf 50929 19279) (.leaf 50951 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 50957 5534) (.leaf 50969 814)) (.fork (.leaf 50971 0) (.leaf 50989 10441))) (.fork (.fork (.leaf 50993 23818) (.leaf 51001 15996)) (.fork (.leaf 51031 0) (.leaf 51043 0)))) (.fork (.fork (.fork (.leaf 51047 0) (.leaf 51059 0)) (.fork (.leaf 51061 24170) (.leaf 51071 0))) (.fork (.fork (.leaf 51109 20898) (.leaf 51131 0)) (.fork (.leaf 51133 7140) (.leaf 51137 14839)))))
    (.fork (.fork (.fork (.fork (.leaf 51151 0) (.leaf 51157 5659)) (.fork (.leaf 51169 19047) (.leaf 51193 16369))) (.fork (.fork (.leaf 51197 9288) (.leaf 51199 0)) (.fork (.leaf 51203 0) (.leaf 51217 7389)))) (.fork (.fork (.fork (.leaf 51229 4583) (.leaf 51239 0)) (.fork (.leaf 51241 19747) (.leaf 51257 1132))) (.fork (.fork (.leaf 51263 0) (.leaf 51283 0)) (.fork (.leaf 51287 0) (.leaf 51307 0))))))))) (.fork (.band 51329 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 51329 8977) (.leaf 51341 19514)) (.fork (.leaf 51343 0) (.leaf 51347 0))) (.fork (.fork (.leaf 51349 8747) (.leaf 51361 23185)) (.fork (.leaf 51383 0) (.leaf 51407 0)))) (.fork (.fork (.fork (.leaf 51413 12980) (.leaf 51419 0)) (.fork (.leaf 51421 23308) (.leaf 51427 0))) (.fork (.fork (.leaf 51431 0) (.leaf 51437 24353)) (.fork (.leaf 51439 0) (.leaf 51449 11061)))))
    (.fork (.fork (.fork (.fork (.leaf 51461 3248) (.leaf 51473 10131)) (.fork (.leaf 51479 0) (.leaf 51481 20857))) (.fork (.fork (.leaf 51487 0) (.leaf 51503 0)) (.fork (.leaf 51511 0) (.leaf 51517 9802)))) (.fork (.fork (.fork (.leaf 51521 321) (.leaf 51539 0)) (.fork (.leaf 51551 0) (.leaf 51563 0))) (.fork (.fork (.leaf 51577 25177) (.leaf 51581 4660)) (.fork (.leaf 51593 19319) (.leaf 51599 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 51607 0) (.leaf 51613 508)) (.fork (.leaf 51631 0) (.leaf 51637 14129))) (.fork (.fork (.leaf 51647 0) (.leaf 51659 0)) (.fork (.leaf 51673 4325) (.leaf 51679 0)))) (.fork (.fork (.fork (.leaf 51683 0) (.leaf 51691 0)) (.fork (.leaf 51713 15967) (.leaf 51719 0))) (.fork (.fork (.leaf 51721 22699) (.leaf 51749 13531)) (.fork (.leaf 51767 0) (.leaf 51769 1944)))))
    (.fork (.fork (.fork (.fork (.leaf 51787 0) (.leaf 51797 20024)) (.fork (.leaf 51803 0) (.leaf 51817 25654))) (.fork (.fork (.leaf 51827 0) (.leaf 51829 6415)) (.fork (.leaf 51839 0) (.leaf 51853 14391)))) (.fork (.fork (.fork (.leaf 51859 0) (.leaf 51869 22744)) (.fork (.leaf 51871 0) (.leaf 51893 25377))) (.fork (.fork (.leaf 51899 0) (.leaf 51907 0)) (.fork (.leaf 51913 21214) (.leaf 51929 7778)))))))) (.fork (.band 51941 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 51941 1780) (.leaf 51949 10124)) (.fork (.leaf 51971 0) (.leaf 51973 1838))) (.fork (.fork (.leaf 51977 17639) (.leaf 51991 0)) (.fork (.leaf 52009 20758) (.leaf 52021 14615)))) (.fork (.fork (.fork (.leaf 52027 0) (.leaf 52051 0)) (.fork (.leaf 52057 15451) (.leaf 52067 0))) (.fork (.fork (.leaf 52069 17819) (.leaf 52081 4245)) (.fork (.leaf 52103 0) (.leaf 52121 23928)))))
    (.fork (.fork (.fork (.fork (.leaf 52127 0) (.leaf 52147 0)) (.fork (.leaf 52153 8006) (.leaf 52163 0))) (.fork (.fork (.leaf 52177 10500) (.leaf 52181 8179)) (.fork (.leaf 52183 0) (.leaf 52189 14865)))) (.fork (.fork (.fork (.leaf 52201 1165) (.leaf 52223 0)) (.fork (.leaf 52237 19525) (.leaf 52249 4044))) (.fork (.fork (.leaf 52253 4397) (.leaf 52259 0)) (.fork (.leaf 52267 0) (.leaf 52289 20363))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 52291 0) (.leaf 52301 16431)) (.fork (.leaf 52313 16823) (.leaf 52321 2355))) (.fork (.fork (.leaf 52361 15333) (.leaf 52363 0)) (.fork (.leaf 52369 1666) (.leaf 52379 0)))) (.fork (.fork (.fork (.leaf 52387 0) (.leaf 52391 0)) (.fork (.leaf 52433 7054) (.leaf 52453 4815))) (.fork (.fork (.leaf 52457 13057) (.leaf 52489 11756)) (.fork (.leaf 52501 13843) (.leaf 52511 0)))))
    (.fork (.fork (.fork (.fork (.leaf 52517 5026) (.leaf 52529 3903)) (.fork (.leaf 52541 5277) (.leaf 52543 0))) (.fork (.fork (.leaf 52553 18058) (.leaf 52561 10746)) (.fork (.leaf 52567 0) (.leaf 52571 0)))) (.fork (.fork (.fork (.leaf 52579 0) (.leaf 52583 0)) (.fork (.leaf 52609 16844) (.leaf 52627 0))) (.fork (.fork (.leaf 52631 0) (.leaf 52639 0)) (.fork (.leaf 52667 0) (.leaf 52673 3799)))))))) (.band 52691 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 52691 0) (.leaf 52697 9895)) (.fork (.leaf 52709 7996) (.leaf 52711 0))) (.fork (.fork (.leaf 52721 9690) (.leaf 52727 0)) (.fork (.leaf 52733 1339) (.leaf 52747 0)))) (.fork (.fork (.fork (.leaf 52757 2568) (.leaf 52769 6069)) (.fork (.leaf 52783 0) (.leaf 52807 0))) (.fork (.fork (.leaf 52813 325) (.leaf 52817 17714)) (.fork (.leaf 52837 22598) (.leaf 52859 0)))))
    (.fork (.fork (.fork (.fork (.leaf 52861 23413) (.leaf 52879 0)) (.fork (.leaf 52883 0) (.leaf 52889 5529))) (.fork (.fork (.leaf 52901 230) (.leaf 52903 0)) (.fork (.leaf 52919 0) (.leaf 52937 9102)))) (.fork (.fork (.fork (.leaf 52951 0) (.leaf 52957 3096)) (.fork (.leaf 52963 0) (.leaf 52967 0))) (.fork (.fork (.leaf 52973 1400) (.leaf 52981 11748)) (.fork (.leaf 52999 0) (.leaf 53003 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 53017 24309) (.leaf 53047 0)) (.fork (.leaf 53051 0) (.leaf 53069 12229))) (.fork (.fork (.leaf 53077 16168) (.leaf 53087 0)) (.fork (.leaf 53089 4931) (.leaf 53093 11904)))) (.fork (.fork (.fork (.leaf 53101 1175) (.leaf 53113 11470)) (.fork (.leaf 53117 10206) (.leaf 53129 3979))) (.fork (.fork (.leaf 53147 0) (.leaf 53149 22674)) (.fork (.leaf 53161 12324) (.leaf 53171 0)))))
    (.fork (.fork (.fork (.fork (.leaf 53173 15682) (.leaf 53189 6244)) (.fork (.leaf 53197 18535) (.leaf 53201 13538))) (.fork (.fork (.leaf 53231 0) (.leaf 53233 18345)) (.fork (.leaf 53239 0) (.leaf 53267 0)))) (.fork (.fork (.fork (.leaf 53269 18141) (.leaf 53279 0)) (.fork (.leaf 53281 15860) (.leaf 53299 0))) (.fork (.fork (.leaf 53309 6302) (.leaf 53323 0)) (.fork (.leaf 53327 0) (.leaf 53353 8658)))))))))))))
    (.fork (.fork (.fork (.fork (.band 53359 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 53359 0) (.leaf 53377 13402)) (.fork (.leaf 53381 20122) (.leaf 53401 3013))) (.fork (.fork (.leaf 53407 0) (.leaf 53411 0)) (.fork (.leaf 53419 0) (.leaf 53437 18056)))) (.fork (.fork (.fork (.leaf 53441 7530) (.leaf 53453 4168)) (.fork (.leaf 53479 0) (.leaf 53503 0))) (.fork (.fork (.leaf 53507 0) (.leaf 53527 0)) (.fork (.leaf 53549 4094) (.leaf 53551 0)))))
    (.fork (.fork (.fork (.fork (.leaf 53569 11112) (.leaf 53591 0)) (.fork (.leaf 53593 14409) (.leaf 53597 23639))) (.fork (.fork (.leaf 53609 25247) (.leaf 53611 0)) (.fork (.leaf 53617 23443) (.leaf 53623 0)))) (.fork (.fork (.fork (.leaf 53629 3964) (.leaf 53633 26399)) (.fork (.leaf 53639 0) (.leaf 53653 17004))) (.fork (.fork (.leaf 53657 4551) (.leaf 53681 5907)) (.fork (.leaf 53693 5723) (.leaf 53699 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 53717 25352) (.leaf 53719 0)) (.fork (.leaf 53731 0) (.leaf 53759 0))) (.fork (.fork (.leaf 53773 12838) (.leaf 53777 2138)) (.fork (.leaf 53783 0) (.leaf 53791 0)))) (.fork (.fork (.fork (.leaf 53813 11159) (.leaf 53819 0)) (.fork (.leaf 53831 0) (.leaf 53849 21586))) (.fork (.fork (.leaf 53857 6966) (.leaf 53861 20842)) (.fork (.leaf 53881 15216) (.leaf 53887 0)))))
    (.fork (.fork (.fork (.fork (.leaf 53891 0) (.leaf 53897 2647)) (.fork (.leaf 53899 0) (.leaf 53917 26378))) (.fork (.fork (.leaf 53923 0) (.leaf 53927 0)) (.fork (.leaf 53939 0) (.leaf 53951 0)))) (.fork (.fork (.fork (.leaf 53959 0) (.leaf 53987 0)) (.fork (.leaf 53993 24902) (.leaf 54001 18452))) (.fork (.fork (.leaf 54011 0) (.leaf 54013 12132)) (.fork (.leaf 54037 18714) (.leaf 54049 7222)))))))) (.band 54059 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 54059 0) (.leaf 54083 0)) (.fork (.leaf 54091 0) (.leaf 54101 8857))) (.fork (.fork (.leaf 54121 329) (.leaf 54133 21719)) (.fork (.leaf 54139 0) (.leaf 54151 0)))) (.fork (.fork (.fork (.leaf 54163 0) (.leaf 54167 0)) (.fork (.leaf 54181 9881) (.leaf 54193 23056))) (.fork (.fork (.leaf 54217 23522) (.leaf 54251 0)) (.fork (.leaf 54269 20528) (.leaf 54277 840)))))
    (.fork (.fork (.fork (.fork (.leaf 54287 0) (.leaf 54293 27030)) (.fork (.leaf 54311 0) (.leaf 54319 0))) (.fork (.fork (.leaf 54323 0) (.leaf 54331 0)) (.fork (.leaf 54347 0) (.leaf 54361 12908)))) (.fork (.fork (.fork (.leaf 54367 0) (.leaf 54371 0)) (.fork (.leaf 54377 6174) (.leaf 54401 7529))) (.fork (.fork (.leaf 54403 0) (.leaf 54409 8928)) (.fork (.leaf 54413 5242) (.leaf 54419 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 54421 13960) (.leaf 54437 19095)) (.fork (.leaf 54443 0) (.leaf 54449 15255))) (.fork (.fork (.leaf 54469 23724) (.leaf 54493 5125)) (.fork (.leaf 54497 522) (.leaf 54499 0)))) (.fork (.fork (.fork (.leaf 54503 0) (.leaf 54517 8024)) (.fork (.leaf 54521 4909) (.leaf 54539 0))) (.fork (.fork (.leaf 54541 11273) (.leaf 54547 0)) (.fork (.leaf 54559 0) (.leaf 54563 0)))))
    (.fork (.fork (.fork (.fork (.leaf 54577 4295) (.leaf 54581 23968)) (.fork (.leaf 54583 0) (.leaf 54601 8796))) (.fork (.fork (.leaf 54617 7908) (.leaf 54623 0)) (.fork (.leaf 54629 21068) (.leaf 54631 0)))) (.fork (.fork (.fork (.leaf 54647 0) (.leaf 54667 0)) (.fork (.leaf 54673 5383) (.leaf 54679 0))) (.fork (.fork (.leaf 54709 13808) (.leaf 54713 9206)) (.fork (.leaf 54721 26509) (.leaf 54727 0))))))))) (.fork (.band 54751 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 54751 0) (.leaf 54767 0)) (.fork (.leaf 54773 12459) (.leaf 54779 0))) (.fork (.fork (.leaf 54787 0) (.leaf 54799 0)) (.fork (.leaf 54829 5262) (.leaf 54833 9349)))) (.fork (.fork (.fork (.leaf 54851 0) (.leaf 54869 12417)) (.fork (.leaf 54877 19934) (.leaf 54881 9842))) (.fork (.fork (.leaf 54907 0) (.leaf 54917 18131)) (.fork (.leaf 54919 0) (.leaf 54941 20873)))))
    (.fork (.fork (.fork (.fork (.leaf 54949 8494) (.leaf 54959 0)) (.fork (.leaf 54973 12904) (.leaf 54979 0))) (.fork (.fork (.leaf 54983 0) (.leaf 55001 20937)) (.fork (.leaf 55009 6997) (.leaf 55021 2415)))) (.fork (.fork (.fork (.leaf 55049 12576) (.leaf 55051 0)) (.fork (.leaf 55057 22192) (.leaf 55061 4098))) (.fork (.fork (.leaf 55073 5909) (.leaf 55079 0)) (.fork (.leaf 55103 0) (.leaf 55109 22283))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 55117 8715) (.leaf 55127 0)) (.fork (.leaf 55147 0) (.leaf 55163 0))) (.fork (.fork (.leaf 55171 0) (.leaf 55201 9506)) (.fork (.leaf 55207 0) (.leaf 55213 12187)))) (.fork (.fork (.fork (.leaf 55217 10107) (.leaf 55219 0)) (.fork (.leaf 55229 27497) (.leaf 55243 0))) (.fork (.fork (.leaf 55249 10559) (.leaf 55259 0)) (.fork (.leaf 55291 0) (.leaf 55313 12107)))))
    (.fork (.fork (.fork (.fork (.leaf 55331 0) (.leaf 55333 14812)) (.fork (.leaf 55337 18621) (.leaf 55339 0))) (.fork (.fork (.leaf 55343 0) (.leaf 55351 0)) (.fork (.leaf 55373 2683) (.leaf 55381 24377)))) (.fork (.fork (.fork (.leaf 55399 0) (.leaf 55411 0)) (.fork (.leaf 55439 0) (.leaf 55441 14440))) (.fork (.fork (.leaf 55457 11158) (.leaf 55469 23820)) (.fork (.leaf 55487 0) (.leaf 55501 2172)))))))) (.band 55511 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 55511 0) (.leaf 55529 12840)) (.fork (.leaf 55541 5705) (.leaf 55547 0))) (.fork (.fork (.leaf 55579 0) (.leaf 55589 22870)) (.fork (.leaf 55603 0) (.leaf 55609 6026)))) (.fork (.fork (.fork (.leaf 55619 0) (.leaf 55621 17644)) (.fork (.leaf 55631 0) (.leaf 55633 2029))) (.fork (.fork (.leaf 55639 0) (.leaf 55661 11618)) (.fork (.leaf 55663 0) (.leaf 55667 0)))))
    (.fork (.fork (.fork (.fork (.leaf 55673 6479) (.leaf 55681 6445)) (.fork (.leaf 55691 0) (.leaf 55697 236))) (.fork (.fork (.leaf 55711 0) (.leaf 55717 19763)) (.fork (.leaf 55721 11097) (.leaf 55733 22006)))) (.fork (.fork (.fork (.leaf 55763 0) (.leaf 55787 0)) (.fork (.leaf 55793 21070) (.leaf 55799 0))) (.fork (.fork (.leaf 55807 0) (.leaf 55813 5006)) (.fork (.leaf 55817 10170) (.leaf 55819 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 55823 0) (.leaf 55829 17658)) (.fork (.leaf 55837 23471) (.leaf 55843 0))) (.fork (.fork (.leaf 55849 16129) (.leaf 55871 0)) (.fork (.leaf 55889 23747) (.leaf 55897 12646)))) (.fork (.fork (.fork (.leaf 55901 2141) (.leaf 55903 0)) (.fork (.leaf 55921 14928) (.leaf 55927 0))) (.fork (.fork (.leaf 55931 0) (.leaf 55933 6368)) (.fork (.leaf 55949 9007) (.leaf 55967 0)))))
    (.fork (.fork (.fork (.fork (.leaf 55987 0) (.leaf 55997 23288)) (.fork (.leaf 56003 0) (.leaf 56009 10010))) (.fork (.fork (.leaf 56039 0) (.leaf 56041 10278)) (.fork (.leaf 56053 14675) (.leaf 56081 4405)))) (.fork (.fork (.fork (.leaf 56087 0) (.leaf 56093 1381)) (.fork (.leaf 56099 0) (.leaf 56101 18950))) (.fork (.fork (.leaf 56113 335) (.leaf 56123 0)) (.fork (.leaf 56131 0) (.leaf 56149 27586)))))))))) (.fork (.fork (.band 56167 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 56167 0) (.leaf 56171 0)) (.fork (.leaf 56179 0) (.leaf 56197 21640))) (.fork (.fork (.leaf 56207 0) (.leaf 56209 1726)) (.fork (.leaf 56237 4580) (.leaf 56239 0)))) (.fork (.fork (.fork (.leaf 56249 5266) (.leaf 56263 0)) (.fork (.leaf 56267 0) (.leaf 56269 16857))) (.fork (.fork (.leaf 56299 0) (.leaf 56311 0)) (.fork (.leaf 56333 5381) (.leaf 56359 0)))))
    (.fork (.fork (.fork (.fork (.leaf 56369 10495) (.leaf 56377 22046)) (.fork (.leaf 56383 0) (.leaf 56393 27931))) (.fork (.fork (.leaf 56401 18550) (.leaf 56417 4282)) (.fork (.leaf 56431 0) (.leaf 56437 23395)))) (.fork (.fork (.fork (.leaf 56443 0) (.leaf 56453 17214)) (.fork (.leaf 56467 0) (.leaf 56473 4211))) (.fork (.fork (.leaf 56477 20905) (.leaf 56479 0)) (.fork (.leaf 56489 23085) (.leaf 56501 21295))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 56503 0) (.leaf 56509 11964)) (.fork (.leaf 56519 0) (.leaf 56527 0))) (.fork (.fork (.leaf 56531 0) (.leaf 56533 21432)) (.fork (.leaf 56543 0) (.leaf 56569 19811)))) (.fork (.fork (.fork (.leaf 56591 0) (.leaf 56597 12364)) (.fork (.leaf 56599 0) (.leaf 56611 0))) (.fork (.fork (.leaf 56629 20544) (.leaf 56633 8544)) (.fork (.leaf 56659 0) (.leaf 56663 0)))))
    (.fork (.fork (.fork (.fork (.leaf 56671 0) (.leaf 56681 7472)) (.fork (.leaf 56687 0) (.leaf 56701 753))) (.fork (.fork (.leaf 56711 0) (.leaf 56713 10243)) (.fork (.leaf 56731 0) (.leaf 56737 11905)))) (.fork (.fork (.fork (.leaf 56747 0) (.leaf 56767 0)) (.fork (.leaf 56773 27426) (.leaf 56779 0))) (.fork (.fork (.leaf 56783 0) (.leaf 56807 0)) (.fork (.leaf 56809 16183) (.leaf 56813 13129)))))))) (.band 56821 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 56821 14072) (.leaf 56827 0)) (.fork (.leaf 56843 0) (.leaf 56857 20268))) (.fork (.fork (.leaf 56873 7300) (.leaf 56891 0)) (.fork (.leaf 56893 19251) (.leaf 56897 15195)))) (.fork (.fork (.fork (.leaf 56909 11660) (.leaf 56911 0)) (.fork (.leaf 56921 6512) (.leaf 56923 0))) (.fork (.fork (.leaf 56929 16724) (.leaf 56941 6957)) (.fork (.leaf 56951 0) (.leaf 56957 19670)))))
    (.fork (.fork (.fork (.fork (.leaf 56963 0) (.leaf 56983 0)) (.fork (.leaf 56989 6790) (.leaf 56993 27396))) (.fork (.fork (.leaf 56999 0) (.leaf 57037 6640)) (.fork (.leaf 57041 8225) (.leaf 57047 0)))) (.fork (.fork (.fork (.leaf 57059 0) (.leaf 57073 14022)) (.fork (.leaf 57077 17455) (.leaf 57089 26834))) (.fork (.fork (.leaf 57097 9149) (.leaf 57107 0)) (.fork (.leaf 57119 0) (.leaf 57131 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 57139 0) (.leaf 57143 0)) (.fork (.leaf 57149 8479) (.leaf 57163 0))) (.fork (.fork (.leaf 57173 7447) (.leaf 57179 0)) (.fork (.leaf 57191 0) (.leaf 57193 8929)))) (.fork (.fork (.fork (.leaf 57203 0) (.leaf 57221 5746)) (.fork (.leaf 57223 0) (.leaf 57241 8699))) (.fork (.fork (.leaf 57251 0) (.leaf 57259 0)) (.fork (.leaf 57269 4572) (.leaf 57271 0)))))
    (.fork (.fork (.fork (.fork (.leaf 57283 0) (.leaf 57287 0)) (.fork (.leaf 57301 4847) (.leaf 57329 8676))) (.fork (.fork (.leaf 57331 0) (.leaf 57347 0)) (.fork (.leaf 57349 27273) (.leaf 57367 0)))) (.fork (.fork (.fork (.leaf 57373 23383) (.leaf 57383 0)) (.fork (.leaf 57389 25700) (.leaf 57397 26229))) (.fork (.fork (.leaf 57413 15767) (.leaf 57427 0)) (.fork (.leaf 57457 20645) (.leaf 57467 0))))))))) (.fork (.band 57487 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 57487 0) (.leaf 57493 26494)) (.fork (.leaf 57503 0) (.leaf 57527 0))) (.fork (.fork (.leaf 57529 22767) (.leaf 57557 14173)) (.fork (.leaf 57559 0) (.leaf 57571 0)))) (.fork (.fork (.fork (.leaf 57587 0) (.leaf 57593 13050)) (.fork (.leaf 57601 240) (.leaf 57637 13517))) (.fork (.fork (.leaf 57641 21254) (.leaf 57649 24741)) (.fork (.leaf 57653 990) (.leaf 57667 0)))))
    (.fork (.fork (.fork (.fork (.leaf 57679 0) (.leaf 57689 866)) (.fork (.leaf 57697 2414) (.leaf 57709 16097))) (.fork (.fork (.leaf 57713 4084) (.leaf 57719 0)) (.fork (.leaf 57727 0) (.leaf 57731 0)))) (.fork (.fork (.fork (.leaf 57737 16201) (.leaf 57751 0)) (.fork (.leaf 57773 16190) (.leaf 57781 4198))) (.fork (.fork (.leaf 57787 0) (.leaf 57791 0)) (.fork (.leaf 57793 20178) (.leaf 57803 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 57809 24437) (.leaf 57829 14781)) (.fork (.leaf 57839 0) (.leaf 57847 0))) (.fork (.fork (.leaf 57853 2936) (.leaf 57859 0)) (.fork (.leaf 57881 5976) (.leaf 57899 0)))) (.fork (.fork (.fork (.leaf 57901 27114) (.leaf 57917 16439)) (.fork (.leaf 57923 0) (.leaf 57943 0))) (.fork (.fork (.leaf 57947 0) (.leaf 57973 3807)) (.fork (.leaf 57977 5496) (.leaf 57991 0)))))
    (.fork (.fork (.fork (.fork (.leaf 58013 10969) (.leaf 58027 0)) (.fork (.leaf 58031 0) (.leaf 58043 0))) (.fork (.fork (.leaf 58049 6255) (.leaf 58057 26007)) (.fork (.leaf 58061 25084) (.leaf 58067 0)))) (.fork (.fork (.fork (.leaf 58073 4968) (.leaf 58099 0)) (.fork (.leaf 58109 25477) (.leaf 58111 0))) (.fork (.fork (.leaf 58129 17681) (.leaf 58147 0)) (.fork (.leaf 58151 0) (.leaf 58153 23193)))))))) (.band 58169 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 58169 16188) (.leaf 58171 0)) (.fork (.leaf 58189 27454) (.leaf 58193 20876))) (.fork (.fork (.leaf 58199 0) (.leaf 58207 0)) (.fork (.leaf 58211 0) (.leaf 58217 763)))) (.fork (.fork (.fork (.leaf 58229 15950) (.leaf 58231 0)) (.fork (.leaf 58237 28621) (.leaf 58243 0))) (.fork (.fork (.leaf 58271 0) (.leaf 58309 1839)) (.fork (.leaf 58313 11311) (.leaf 58321 6157)))))
    (.fork (.fork (.fork (.fork (.leaf 58337 3631) (.leaf 58363 0)) (.fork (.leaf 58367 0) (.leaf 58369 5967))) (.fork (.fork (.leaf 58379 0) (.leaf 58391 0)) (.fork (.leaf 58393 26109) (.leaf 58403 0)))) (.fork (.fork (.fork (.leaf 58411 0) (.leaf 58417 17843)) (.fork (.leaf 58427 0) (.leaf 58439 0))) (.fork (.fork (.leaf 58441 22159) (.leaf 58451 0)) (.fork (.leaf 58453 7028) (.leaf 58477 5748))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 58481 2912) (.leaf 58511 0)) (.fork (.leaf 58537 28998) (.leaf 58543 0))) (.fork (.fork (.leaf 58549 7251) (.leaf 58567 0)) (.fork (.leaf 58573 19605) (.leaf 58579 0)))) (.fork (.fork (.fork (.leaf 58601 16248) (.leaf 58603 0)) (.fork (.leaf 58613 16712) (.leaf 58631 0))) (.fork (.fork (.leaf 58657 2434) (.leaf 58661 28725)) (.fork (.leaf 58679 0) (.leaf 58687 0)))))
    (.fork (.fork (.fork (.fork (.leaf 58693 27231) (.leaf 58699 0)) (.fork (.leaf 58711 0) (.leaf 58727 0))) (.fork (.fork (.leaf 58733 22571) (.leaf 58741 16504)) (.fork (.leaf 58757 24868) (.leaf 58763 0)))) (.fork (.fork (.fork (.leaf 58771 0) (.leaf 58787 0)) (.fork (.leaf 58789 27451) (.leaf 58831 0))) (.fork (.fork (.leaf 58889 1415) (.leaf 58897 9962)) (.fork (.leaf 58901 12091) (.leaf 58907 0)))))))))))
    (.fork (.fork (.fork (.band 58909 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 58909 13568) (.leaf 58913 6068)) (.fork (.leaf 58921 14241) (.leaf 58937 3952))) (.fork (.fork (.leaf 58943 0) (.leaf 58963 0)) (.fork (.leaf 58967 0) (.leaf 58979 0)))) (.fork (.fork (.fork (.leaf 58991 0) (.leaf 58997 8615)) (.fork (.leaf 59009 12606) (.leaf 59011 0))) (.fork (.fork (.leaf 59021 18478) (.leaf 59023 0)) (.fork (.leaf 59029 876) (.leaf 59051 0)))))
    (.fork (.fork (.fork (.fork (.leaf 59053 29405) (.leaf 59063 0)) (.fork (.leaf 59069 18098) (.leaf 59077 28392))) (.fork (.fork (.leaf 59083 0) (.leaf 59093 5128)) (.fork (.leaf 59107 0) (.leaf 59113 22137)))) (.fork (.fork (.fork (.leaf 59119 0) (.leaf 59123 0)) (.fork (.leaf 59141 25456) (.leaf 59149 17769))) (.fork (.fork (.leaf 59159 0) (.leaf 59167 0)) (.fork (.leaf 59183 0) (.leaf 59197 8379))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 59207 0) (.leaf 59209 15322)) (.fork (.leaf 59219 0) (.leaf 59221 18180))) (.fork (.fork (.leaf 59233 21748) (.leaf 59239 0)) (.fork (.leaf 59243 0) (.leaf 59263 0)))) (.fork (.fork (.fork (.leaf 59273 12795) (.leaf 59281 10127)) (.fork (.leaf 59333 17560) (.leaf 59341 1218))) (.fork (.fork (.leaf 59351 0) (.leaf 59357 20223)) (.fork (.leaf 59359 0) (.leaf 59369 18001)))))
    (.fork (.fork (.fork (.fork (.leaf 59377 21435) (.leaf 59387 0)) (.fork (.leaf 59393 27126) (.leaf 59399 0))) (.fork (.fork (.leaf 59407 0) (.leaf 59417 22407)) (.fork (.leaf 59419 0) (.leaf 59441 22138)))) (.fork (.fork (.fork (.leaf 59443 0) (.leaf 59447 0)) (.fork (.leaf 59453 2248) (.leaf 59467 0))) (.fork (.fork (.leaf 59471 0) (.leaf 59473 14039)) (.fork (.leaf 59497 7794) (.leaf 59509 24116)))))))) (.band 59513 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 59513 345) (.leaf 59539 0)) (.fork (.leaf 59557 19378) (.leaf 59561 11961))) (.fork (.fork (.leaf 59567 0) (.leaf 59581 22565)) (.fork (.leaf 59611 0) (.leaf 59617 6597)))) (.fork (.fork (.fork (.leaf 59621 10727) (.leaf 59627 0)) (.fork (.leaf 59629 15236) (.leaf 59651 0))) (.fork (.fork (.leaf 59659 0) (.leaf 59663 0)) (.fork (.leaf 59669 3259) (.leaf 59671 0)))))
    (.fork (.fork (.fork (.fork (.leaf 59693 21974) (.leaf 59699 0)) (.fork (.leaf 59707 0) (.leaf 59723 0))) (.fork (.fork (.leaf 59729 7767) (.leaf 59743 0)) (.fork (.leaf 59747 0) (.leaf 59753 773)))) (.fork (.fork (.fork (.leaf 59771 0) (.leaf 59779 0)) (.fork (.leaf 59791 0) (.leaf 59797 22743))) (.fork (.fork (.leaf 59809 24173) (.leaf 59833 6402)) (.fork (.leaf 59863 0) (.leaf 59879 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 59887 0) (.leaf 59921 17519)) (.fork (.leaf 59929 25509) (.leaf 59951 0))) (.fork (.fork (.leaf 59957 2521) (.leaf 59971 0)) (.fork (.leaf 59981 7608) (.leaf 59999 0)))) (.fork (.fork (.fork (.leaf 60013 16459) (.leaf 60017 28639)) (.fork (.leaf 60029 29892) (.leaf 60037 7787))) (.fork (.fork (.leaf 60041 14949) (.leaf 60077 26640)) (.fork (.leaf 60083 0) (.leaf 60089 22564)))))
    (.fork (.fork (.fork (.fork (.leaf 60091 0) (.leaf 60101 18349)) (.fork (.leaf 60103 0) (.leaf 60107 0))) (.fork (.fork (.leaf 60127 0) (.leaf 60133 25348)) (.fork (.leaf 60139 0) (.leaf 60149 22940)))) (.fork (.fork (.fork (.leaf 60161 9616) (.leaf 60167 0)) (.fork (.leaf 60169 25050) (.leaf 60209 19954))) (.fork (.fork (.leaf 60217 11974) (.leaf 60223 0)) (.fork (.leaf 60251 0) (.leaf 60257 16136))))))))) (.fork (.band 60259 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 60259 0) (.leaf 60271 0)) (.fork (.leaf 60289 27799) (.leaf 60293 7468))) (.fork (.fork (.leaf 60317 3998) (.leaf 60331 0)) (.fork (.leaf 60337 23044) (.leaf 60343 0)))) (.fork (.fork (.fork (.leaf 60353 25016) (.leaf 60373 777)) (.fork (.leaf 60383 0) (.leaf 60397 20610))) (.fork (.fork (.leaf 60413 11234) (.leaf 60427 0)) (.fork (.leaf 60443 0) (.leaf 60449 2115)))))
    (.fork (.fork (.fork (.fork (.leaf 60457 16651) (.leaf 60493 7966)) (.fork (.leaf 60497 15620) (.leaf 60509 19264))) (.fork (.fork (.leaf 60521 29817) (.leaf 60527 0)) (.fork (.leaf 60539 0) (.leaf 60589 10766)))) (.fork (.fork (.fork (.leaf 60601 12615) (.leaf 60607 0)) (.fork (.leaf 60611 0) (.leaf 60617 7731))) (.fork (.fork (.leaf 60623 0) (.leaf 60631 0)) (.fork (.leaf 60637 16515) (.leaf 60647 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 60649 19717) (.leaf 60659 0)) (.fork (.leaf 60661 8539) (.leaf 60679 0))) (.fork (.fork (.leaf 60689 17451) (.leaf 60703 0)) (.fork (.leaf 60719 0) (.leaf 60727 0)))) (.fork (.fork (.fork (.leaf 60733 22706) (.leaf 60737 29082)) (.fork (.leaf 60757 24724) (.leaf 60761 1743))) (.fork (.fork (.leaf 60763 0) (.leaf 60773 25866)) (.fork (.leaf 60779 0) (.leaf 60793 29499)))))
    (.fork (.fork (.fork (.fork (.leaf 60811 0) (.leaf 60821 8198)) (.fork (.leaf 60859 0) (.leaf 60869 2813))) (.fork (.fork (.leaf 60887 0) (.leaf 60889 26321)) (.fork (.leaf 60899 0) (.leaf 60901 349)))) (.fork (.fork (.fork (.leaf 60913 24435) (.leaf 60917 4591)) (.fork (.leaf 60919 0) (.leaf 60923 0))) (.fork (.fork (.leaf 60937 27182) (.leaf 60943 0)) (.fork (.leaf 60953 17875) (.leaf 60961 16594)))))))) (.band 61001 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 61001 8826) (.leaf 61007 0)) (.fork (.leaf 61027 0) (.leaf 61031 0))) (.fork (.fork (.leaf 61043 0) (.leaf 61051 0)) (.fork (.leaf 61057 6256) (.leaf 61091 0)))) (.fork (.fork (.fork (.leaf 61099 0) (.leaf 61121 14536)) (.fork (.leaf 61129 21316) (.leaf 61141 14664))) (.fork (.fork (.leaf 61151 0) (.leaf 61153 25501)) (.fork (.leaf 61169 10287) (.leaf 61211 0)))))
    (.fork (.fork (.fork (.fork (.leaf 61223 0) (.leaf 61231 0)) (.fork (.leaf 61253 26987) (.leaf 61261 29463))) (.fork (.fork (.leaf 61283 0) (.leaf 61291 0)) (.fork (.leaf 61297 7094) (.leaf 61331 0)))) (.fork (.fork (.fork (.leaf 61333 23838) (.leaf 61339 0)) (.fork (.leaf 61343 0) (.leaf 61357 4240))) (.fork (.fork (.leaf 61363 0) (.leaf 61379 0)) (.fork (.leaf 61381 15829) (.leaf 61403 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 61409 9199) (.leaf 61417 4767)) (.fork (.leaf 61441 28946) (.leaf 61463 0))) (.fork (.fork (.leaf 61469 14552) (.leaf 61471 0)) (.fork (.leaf 61483 0) (.leaf 61487 0)))) (.fork (.fork (.fork (.leaf 61493 25145) (.leaf 61507 0)) (.fork (.leaf 61511 0) (.leaf 61519 0))) (.fork (.fork (.leaf 61543 0) (.leaf 61547 0)) (.fork (.leaf 61553 17622) (.leaf 61559 0)))))
    (.fork (.fork (.fork (.fork (.leaf 61561 25987) (.leaf 61583 0)) (.fork (.leaf 61603 0) (.leaf 61609 25567))) (.fork (.fork (.leaf 61613 24575) (.leaf 61627 0)) (.fork (.leaf 61631 0) (.leaf 61637 11501)))) (.fork (.fork (.fork (.leaf 61643 0) (.leaf 61651 0)) (.fork (.leaf 61657 8347) (.leaf 61667 0))) (.fork (.fork (.leaf 61673 4725) (.leaf 61681 1024)) (.fork (.leaf 61687 0) (.leaf 61703 0)))))))))) (.fork (.fork (.band 61717 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 61717 29169) (.leaf 61723 0)) (.fork (.leaf 61729 8214) (.leaf 61751 0))) (.fork (.fork (.leaf 61757 24882) (.leaf 61781 13025)) (.fork (.leaf 61813 4342) (.leaf 61819 0)))) (.fork (.fork (.fork (.leaf 61837 26581) (.leaf 61843 0)) (.fork (.leaf 61861 28594) (.leaf 61871 0))) (.fork (.fork (.leaf 61879 0) (.leaf 61909 26819)) (.fork (.leaf 61927 0) (.leaf 61933 18825)))))
    (.fork (.fork (.fork (.fork (.leaf 61949 11335) (.leaf 61961 9863)) (.fork (.leaf 61967 0) (.leaf 61979 0))) (.fork (.fork (.leaf 61981 2914) (.leaf 61987 0)) (.fork (.leaf 61991 0) (.leaf 62003 0)))) (.fork (.fork (.fork (.leaf 62011 0) (.leaf 62017 15442)) (.fork (.leaf 62039 0) (.leaf 62047 0))) (.fork (.fork (.leaf 62053 15374) (.leaf 62057 10250)) (.fork (.leaf 62071 0) (.leaf 62081 12027))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 62099 0) (.leaf 62119 0)) (.fork (.leaf 62129 29812) (.leaf 62131 0))) (.fork (.fork (.leaf 62137 17062) (.leaf 62141 4058)) (.fork (.leaf 62143 0) (.leaf 62171 0)))) (.fork (.fork (.fork (.leaf 62189 3943) (.leaf 62191 0)) (.fork (.leaf 62201 15862) (.leaf 62207 0))) (.fork (.fork (.leaf 62213 3545) (.leaf 62219 0)) (.fork (.leaf 62233 25345) (.leaf 62273 558)))))
    (.fork (.fork (.fork (.fork (.leaf 62297 11276) (.leaf 62299 0)) (.fork (.leaf 62303 0) (.leaf 62311 0))) (.fork (.fork (.leaf 62323 0) (.leaf 62327 0)) (.fork (.leaf 62347 0) (.leaf 62351 0)))) (.fork (.fork (.fork (.leaf 62383 0) (.leaf 62401 28068)) (.fork (.leaf 62417 16621) (.leaf 62423 0))) (.fork (.fork (.leaf 62459 0) (.leaf 62467 0)) (.fork (.leaf 62473 1346) (.leaf 62477 21912)))))))) (.band 62483 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 62483 0) (.leaf 62497 30969)) (.fork (.leaf 62501 250) (.leaf 62507 0))) (.fork (.fork (.leaf 62533 18863) (.leaf 62539 0)) (.fork (.leaf 62549 26771) (.leaf 62563 0)))) (.fork (.fork (.fork (.leaf 62581 27786) (.leaf 62591 0)) (.fork (.leaf 62597 11000) (.leaf 62603 0))) (.fork (.fork (.leaf 62617 22528) (.leaf 62627 0)) (.fork (.leaf 62633 15068) (.leaf 62639 0)))))
    (.fork (.fork (.fork (.fork (.leaf 62653 11208) (.leaf 62659 0)) (.fork (.leaf 62683 0) (.leaf 62687 0))) (.fork (.fork (.leaf 62701 21536) (.leaf 62723 0)) (.fork (.leaf 62731 0) (.leaf 62743 0)))) (.fork (.fork (.fork (.leaf 62753 10234) (.leaf 62761 25716)) (.fork (.leaf 62773 25414) (.leaf 62791 0))) (.fork (.fork (.leaf 62801 15387) (.leaf 62819 0)) (.fork (.leaf 62827 0) (.leaf 62851 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 62861 19864) (.leaf 62869 6885)) (.fork (.leaf 62873 16986) (.leaf 62897 5790))) (.fork (.fork (.leaf 62903 0) (.leaf 62921 6665)) (.fork (.leaf 62927 0) (.leaf 62929 6031)))) (.fork (.fork (.fork (.leaf 62939 0) (.leaf 62969 2144)) (.fork (.leaf 62971 0) (.leaf 62981 8101))) (.fork (.fork (.leaf 62983 0) (.leaf 62987 0)) (.fork (.leaf 62989 18736) (.leaf 63029 21934)))))
    (.fork (.fork (.fork (.fork (.leaf 63031 0) (.leaf 63059 0)) (.fork (.leaf 63067 0) (.leaf 63073 17234))) (.fork (.fork (.leaf 63079 0) (.leaf 63097 29149)) (.fork (.leaf 63103 0) (.leaf 63113 14924)))) (.fork (.fork (.fork (.leaf 63127 0) (.leaf 63131 0)) (.fork (.leaf 63149 21725) (.leaf 63179 0))) (.fork (.fork (.leaf 63197 4532) (.leaf 63199 0)) (.fork (.leaf 63211 0) (.leaf 63241 10015))))))))) (.fork (.band 63247 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 63247 0) (.leaf 63277 24776)) (.fork (.leaf 63281 31187) (.leaf 63299 0))) (.fork (.fork (.leaf 63311 0) (.leaf 63313 9228)) (.fork (.leaf 63317 26726) (.leaf 63331 0)))) (.fork (.fork (.fork (.leaf 63337 24005) (.leaf 63347 0)) (.fork (.leaf 63353 19159) (.leaf 63361 18377))) (.fork (.fork (.leaf 63367 0) (.leaf 63377 30528)) (.fork (.leaf 63389 9832) (.leaf 63391 0)))))
    (.fork (.fork (.fork (.fork (.leaf 63397 15990) (.leaf 63409 5389)) (.fork (.leaf 63419 0) (.leaf 63421 21443))) (.fork (.fork (.leaf 63439 0) (.leaf 63443 0)) (.fork (.leaf 63463 0) (.leaf 63467 0)))) (.fork (.fork (.fork (.leaf 63473 11407) (.leaf 63487 0)) (.fork (.leaf 63493 18422) (.leaf 63499 0))) (.fork (.fork (.leaf 63521 797) (.leaf 63527 0)) (.fork (.leaf 63533 11479) (.leaf 63541 21955))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 63559 0) (.leaf 63577 29129)) (.fork (.leaf 63587 0) (.leaf 63589 13481))) (.fork (.fork (.leaf 63599 0) (.leaf 63601 14304)) (.fork (.leaf 63607 0) (.leaf 63611 0)))) (.fork (.fork (.fork (.leaf 63617 16443) (.leaf 63629 27189)) (.fork (.leaf 63647 0) (.leaf 63649 16875))) (.fork (.fork (.leaf 63659 0) (.leaf 63667 0)) (.fork (.leaf 63671 0) (.leaf 63689 6233)))))
    (.fork (.fork (.fork (.fork (.leaf 63691 0) (.leaf 63697 17225)) (.fork (.leaf 63703 0) (.leaf 63709 7219))) (.fork (.fork (.leaf 63719 0) (.leaf 63727 0)) (.fork (.leaf 63737 12676) (.leaf 63743 0)))) (.fork (.fork (.fork (.leaf 63761 3920) (.leaf 63773 31078)) (.fork (.leaf 63781 27529) (.leaf 63793 22530))) (.fork (.fork (.leaf 63799 0) (.leaf 63803 0)) (.fork (.leaf 63809 19661) (.leaf 63823 0)))))))) (.fork (.band 63839 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 63839 0) (.leaf 63841 21014)) (.fork (.leaf 63853 9353) (.leaf 63857 29411))) (.fork (.fork (.leaf 63863 0) (.leaf 63901 23422)) (.fork (.leaf 63907 0) (.leaf 63913 9439)))) (.fork (.fork (.fork (.leaf 63929 5614) (.leaf 63949 15527)) (.fork (.leaf 63977 22500) (.leaf 63997 6504))) (.fork (.fork (.leaf 64007 0) (.leaf 64013 31880)) (.fork (.leaf 64019 0) (.leaf 64033 2795)))))
    (.fork (.fork (.fork (.fork (.leaf 64037 28162) (.leaf 64063 0)) (.fork (.leaf 64067 0) (.leaf 64081 18228))) (.fork (.fork (.leaf 64091 0) (.leaf 64109 19258)) (.fork (.leaf 64123 0) (.leaf 64151 0)))) (.fork (.fork (.fork (.leaf 64153 5325) (.leaf 64157 24538)) (.fork (.leaf 64171 0) (.leaf 64187 0))) (.fork (.fork (.leaf 64189 18832) (.leaf 64217 11913)) (.fork (.leaf 64223 0) (.leaf 64231 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 64237 31596) (.leaf 64271 0)) (.fork (.leaf 64279 0) (.leaf 64283 0))) (.fork (.fork (.leaf 64301 16217) (.leaf 64303 0)) (.fork (.leaf 64319 0) (.leaf 64327 0)))) (.fork (.fork (.fork (.leaf 64333 3560) (.leaf 64373 29971)) (.fork (.leaf 64381 6832) (.leaf 64399 0))) (.fork (.fork (.leaf 64403 0) (.leaf 64433 2500)) (.fork (.leaf 64439 0) (.leaf 64451 0)))))
    (.fork (.fork (.fork (.fork (.leaf 64453 25853) (.leaf 64483 0)) (.fork (.leaf 64489 28751) (.leaf 64499 0))) (.fork (.fork (.leaf 64513 28837) (.leaf 64553 8631)) (.fork (.leaf 64567 0) (.leaf 64577 14556)))) (.fork (.fork (.fork (.leaf 64579 0) (.leaf 64591 0)) (.fork (.leaf 64601 17759) (.leaf 64609 18310))) (.fork (.fork (.leaf 64613 15357) (.leaf 64621 3420)) (.fork (.leaf 64627 0) (.leaf 64633 23181)))))))) (.band 64661 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 64661 3062) (.leaf 64663 0)) (.fork (.leaf 64667 0) (.leaf 64679 0))) (.fork (.fork (.leaf 64693 4442) (.leaf 64709 30284)) (.fork (.leaf 64717 31333) (.leaf 64747 0)))) (.fork (.fork (.fork (.leaf 64763 0) (.leaf 64781 5351)) (.fork (.leaf 64783 0) (.leaf 64793 2305))) (.fork (.fork (.leaf 64811 0) (.leaf 64817 25175)) (.fork (.leaf 64849 26555) (.leaf 64853 1050)))))
    (.fork (.fork (.fork (.fork (.leaf 64871 0) (.leaf 64877 27330)) (.fork (.leaf 64879 0) (.leaf 64891 0))) (.fork (.fork (.leaf 64901 13240) (.leaf 64919 0)) (.fork (.leaf 64921 14648) (.leaf 64927 0)))) (.fork (.fork (.fork (.leaf 64937 25095) (.leaf 64951 0)) (.fork (.leaf 64969 10675) (.leaf 64997 22703))) (.fork (.fork (.leaf 65003 0) (.leaf 65011 0)) (.fork (.leaf 65027 0) (.leaf 65029 32387))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 65033 22363) (.leaf 65053 14859)) (.fork (.leaf 65063 0) (.leaf 65071 0))) (.fork (.fork (.leaf 65089 8168) (.leaf 65099 0)) (.fork (.leaf 65101 12760) (.leaf 65111 0)))) (.fork (.fork (.fork (.leaf 65119 0) (.leaf 65123 0)) (.fork (.leaf 65129 18426) (.leaf 65141 15644))) (.fork (.fork (.leaf 65147 0) (.leaf 65167 0)) (.fork (.leaf 65171 0) (.leaf 65173 25997)))))
    (.fork (.fork (.fork (.fork (.leaf 65179 0) (.leaf 65183 0)) (.fork (.leaf 65203 0) (.leaf 65213 17650))) (.fork (.fork (.leaf 65239 0) (.leaf 65257 19485)) (.fork (.leaf 65267 0) (.leaf 65269 20339)))) (.fork (.fork (.fork (.leaf 65287 0) (.leaf 65293 23868)) (.fork (.leaf 65309 8621) (.leaf 65323 0))) (.fork (.fork (.leaf 65327 0) (.leaf 65353 10633)) (.fork (.leaf 65357 9006) (.leaf 65371 0))))))))))))))
    (.fork (.fork (.fork (.fork (.fork (.band 65381 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 65381 31151) (.leaf 65393 13263)) (.fork (.leaf 65407 0) (.leaf 65413 2062))) (.fork (.fork (.leaf 65419 0) (.leaf 65423 0)) (.fork (.leaf 65437 572) (.leaf 65447 0)))) (.fork (.fork (.fork (.leaf 65449 22086) (.leaf 65479 0)) (.fork (.leaf 65497 8603) (.leaf 65519 0))) (.fork (.fork (.leaf 65521 24297) (.leaf 65537 256)) (.fork (.leaf 65539 0) (.leaf 65543 0)))))
    (.fork (.fork (.fork (.fork (.leaf 65551 0) (.leaf 65557 25850)) (.fork (.leaf 65563 0) (.leaf 65579 0))) (.fork (.fork (.leaf 65581 24888) (.leaf 65587 0)) (.fork (.leaf 65599 0) (.leaf 65609 4927)))) (.fork (.fork (.fork (.leaf 65617 14610) (.leaf 65629 14801)) (.fork (.leaf 65633 18335) (.leaf 65647 0))) (.fork (.fork (.leaf 65651 0) (.leaf 65657 23852)) (.fork (.leaf 65677 26086) (.leaf 65687 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 65699 0) (.leaf 65701 12625)) (.fork (.leaf 65707 0) (.leaf 65713 15385))) (.fork (.fork (.leaf 65717 28787) (.leaf 65719 0)) (.fork (.leaf 65729 27299) (.leaf 65731 0)))) (.fork (.fork (.fork (.leaf 65761 4367) (.leaf 65777 28306)) (.fork (.leaf 65789 10059) (.leaf 65809 21162))) (.fork (.fork (.leaf 65827 0) (.leaf 65831 0)) (.fork (.leaf 65837 4057) (.leaf 65839 0)))))
    (.fork (.fork (.fork (.fork (.leaf 65843 0) (.leaf 65851 0)) (.fork (.leaf 65867 0) (.leaf 65881 7961))) (.fork (.fork (.leaf 65899 0) (.leaf 65921 13513)) (.fork (.leaf 65927 0) (.leaf 65929 20330)))) (.fork (.fork (.fork (.leaf 65951 0) (.leaf 65957 24561)) (.fork (.leaf 65963 0) (.leaf 65981 23489))) (.fork (.fork (.leaf 65983 0) (.leaf 65993 9846)) (.fork (.leaf 66029 23283) (.leaf 66037 3380)))))))) (.band 66041 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 66041 17143) (.leaf 66047 0)) (.fork (.leaf 66067 0) (.leaf 66071 0))) (.fork (.fork (.leaf 66083 0) (.leaf 66089 12918)) (.fork (.leaf 66103 0) (.leaf 66107 0)))) (.fork (.fork (.fork (.leaf 66109 5936) (.leaf 66137 31883)) (.fork (.leaf 66161 10596) (.leaf 66169 17868))) (.fork (.fork (.leaf 66173 2933) (.leaf 66179 0)) (.fork (.leaf 66191 0) (.leaf 66221 10860)))))
    (.fork (.fork (.fork (.fork (.leaf 66239 0) (.leaf 66271 0)) (.fork (.leaf 66293 10644) (.leaf 66301 9788))) (.fork (.fork (.leaf 66337 32475) (.leaf 66343 0)) (.fork (.leaf 66347 0) (.leaf 66359 0)))) (.fork (.fork (.fork (.leaf 66361 14890) (.leaf 66373 25826)) (.fork (.leaf 66377 13742) (.leaf 66383 0))) (.fork (.fork (.leaf 66403 0) (.leaf 66413 23406)) (.fork (.leaf 66431 0) (.leaf 66449 23270))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 66457 28829) (.leaf 66463 0)) (.fork (.leaf 66467 0) (.leaf 66491 0))) (.fork (.fork (.leaf 66499 0) (.leaf 66509 22608)) (.fork (.leaf 66523 0) (.leaf 66529 14520)))) (.fork (.fork (.fork (.leaf 66533 9061) (.leaf 66541 20696)) (.fork (.leaf 66553 23544) (.leaf 66569 8986))) (.fork (.fork (.leaf 66571 0) (.leaf 66587 0)) (.fork (.leaf 66593 11195) (.leaf 66601 12206)))))
    (.fork (.fork (.fork (.fork (.leaf 66617 22084) (.leaf 66629 3586)) (.fork (.leaf 66643 0) (.leaf 66653 29583))) (.fork (.fork (.leaf 66683 0) (.leaf 66697 10233)) (.fork (.leaf 66701 13872) (.leaf 66713 19249)))) (.fork (.fork (.fork (.leaf 66721 2544) (.leaf 66733 30780)) (.fork (.leaf 66739 0) (.leaf 66749 817))) (.fork (.fork (.leaf 66751 0) (.leaf 66763 0)) (.fork (.leaf 66791 0) (.leaf 66797 28412))))))))) (.fork (.band 66809 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 66809 27975) (.leaf 66821 9679)) (.fork (.leaf 66841 6129) (.leaf 66851 0))) (.fork (.fork (.leaf 66853 23580) (.leaf 66863 0)) (.fork (.leaf 66877 20338) (.leaf 66883 0)))) (.fork (.fork (.fork (.leaf 66889 10531) (.leaf 66919 0)) (.fork (.leaf 66923 0) (.leaf 66931 0))) (.fork (.fork (.leaf 66943 0) (.leaf 66947 0)) (.fork (.leaf 66949 15630) (.leaf 66959 0)))))
    (.fork (.fork (.fork (.fork (.leaf 66973 1509) (.leaf 66977 9909)) (.fork (.leaf 67003 0) (.leaf 67021 26363))) (.fork (.fork (.leaf 67033 11570) (.leaf 67043 0)) (.fork (.leaf 67049 33235) (.leaf 67057 27504)))) (.fork (.fork (.fork (.leaf 67061 8455) (.leaf 67073 2088)) (.fork (.leaf 67079 0) (.leaf 67103 0))) (.fork (.fork (.leaf 67121 27522) (.leaf 67129 11639)) (.fork (.leaf 67139 0) (.leaf 67141 16061))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 67153 14755) (.leaf 67157 2024)) (.fork (.leaf 67169 16181) (.leaf 67181 6744))) (.fork (.fork (.leaf 67187 0) (.leaf 67189 8073)) (.fork (.leaf 67211 0) (.leaf 67213 3611)))) (.fork (.fork (.fork (.leaf 67217 6564) (.leaf 67219 0)) (.fork (.leaf 67231 0) (.leaf 67247 0))) (.fork (.fork (.leaf 67261 7802) (.leaf 67271 0)) (.fork (.leaf 67273 18635) (.leaf 67289 16498)))))
    (.fork (.fork (.fork (.fork (.leaf 67307 0) (.leaf 67339 0)) (.fork (.leaf 67343 0) (.leaf 67349 22572))) (.fork (.fork (.leaf 67369 28820) (.leaf 67391 0)) (.fork (.leaf 67399 0) (.leaf 67409 19377)))) (.fork (.fork (.fork (.leaf 67411 0) (.leaf 67421 25868)) (.fork (.leaf 67427 0) (.leaf 67429 25906))) (.fork (.fork (.leaf 67433 7885) (.leaf 67447 0)) (.fork (.leaf 67453 32895) (.leaf 67477 10027)))))))) (.band 67481 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 67481 3387) (.leaf 67489 27768)) (.fork (.leaf 67493 30201) (.leaf 67499 0))) (.fork (.fork (.leaf 67511 0) (.leaf 67523 0)) (.fork (.leaf 67531 0) (.leaf 67537 6291)))) (.fork (.fork (.fork (.leaf 67547 0) (.leaf 67559 0)) (.fork (.leaf 67567 0) (.leaf 67577 3722))) (.fork (.fork (.leaf 67579 0) (.leaf 67589 29884)) (.fork (.leaf 67601 260) (.leaf 67607 0)))))
    (.fork (.fork (.fork (.fork (.leaf 67619 0) (.leaf 67631 0)) (.fork (.leaf 67651 0) (.leaf 67679 0))) (.fork (.fork (.leaf 67699 0) (.leaf 67709 25091)) (.fork (.leaf 67723 0) (.leaf 67733 823)))) (.fork (.fork (.fork (.leaf 67741 15145) (.leaf 67751 0)) (.fork (.leaf 67757 2616) (.leaf 67759 0))) (.fork (.fork (.leaf 67763 0) (.leaf 67777 25859)) (.fork (.leaf 67783 0) (.leaf 67789 15502))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 67801 5368) (.leaf 67807 0)) (.fork (.leaf 67819 0) (.leaf 67829 30659))) (.fork (.fork (.leaf 67843 0) (.leaf 67853 27356)) (.fork (.leaf 67867 0) (.leaf 67883 0)))) (.fork (.fork (.fork (.leaf 67891 0) (.leaf 67901 28134)) (.fork (.leaf 67927 0) (.leaf 67931 0))) (.fork (.fork (.leaf 67933 1843) (.leaf 67939 0)) (.fork (.leaf 67943 0) (.leaf 67957 7777)))))
    (.fork (.fork (.fork (.fork (.leaf 67961 10717) (.leaf 67967 0)) (.fork (.leaf 67979 0) (.leaf 67987 0))) (.fork (.fork (.leaf 67993 21315) (.leaf 68023 0)) (.fork (.leaf 68041 25908) (.leaf 68053 14407)))) (.fork (.fork (.fork (.leaf 68059 0) (.leaf 68071 0)) (.fork (.leaf 68087 0) (.leaf 68099 0))) (.fork (.fork (.leaf 68111 0) (.leaf 68113 23600)) (.fork (.leaf 68141 24745) (.leaf 68147 0)))))))))) (.fork (.fork (.band 68161 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 68161 10959) (.leaf 68171 0)) (.fork (.leaf 68207 0) (.leaf 68209 1989))) (.fork (.fork (.leaf 68213 22543) (.leaf 68219 0)) (.fork (.leaf 68227 0) (.leaf 68239 0)))) (.fork (.fork (.fork (.leaf 68261 17944) (.leaf 68279 0)) (.fork (.leaf 68281 12105) (.leaf 68311 0))) (.fork (.fork (.leaf 68329 20236) (.leaf 68351 0)) (.fork (.leaf 68371 0) (.leaf 68389 5900)))))
    (.fork (.fork (.fork (.fork (.leaf 68399 0) (.leaf 68437 13075)) (.fork (.leaf 68443 0) (.leaf 68447 0))) (.fork (.fork (.leaf 68449 7274) (.leaf 68473 2251)) (.fork (.leaf 68477 21280) (.leaf 68483 0)))) (.fork (.fork (.fork (.leaf 68489 2236) (.leaf 68491 0)) (.fork (.leaf 68501 16522) (.leaf 68507 0))) (.fork (.fork (.leaf 68521 3413) (.leaf 68531 0)) (.fork (.leaf 68539 0) (.leaf 68543 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 68567 0) (.leaf 68581 27127)) (.fork (.leaf 68597 5450) (.leaf 68611 0))) (.fork (.fork (.leaf 68633 25229) (.leaf 68639 0)) (.fork (.leaf 68659 0) (.leaf 68669 27520)))) (.fork (.fork (.fork (.leaf 68683 0) (.leaf 68687 0)) (.fork (.leaf 68699 0) (.leaf 68711 0))) (.fork (.fork (.leaf 68713 26383) (.leaf 68729 9700)) (.fork (.leaf 68737 28269) (.leaf 68743 0)))))
    (.fork (.fork (.fork (.fork (.leaf 68749 33719) (.leaf 68767 0)) (.fork (.leaf 68771 0) (.leaf 68777 29867))) (.fork (.fork (.leaf 68791 0) (.leaf 68813 31780)) (.fork (.leaf 68819 0) (.leaf 68821 371)))) (.fork (.fork (.fork (.leaf 68863 0) (.leaf 68879 0)) (.fork (.leaf 68881 18752) (.leaf 68891 0))) (.fork (.fork (.leaf 68897 27159) (.leaf 68899 0)) (.fork (.leaf 68903 0) (.leaf 68909 12801)))))))) (.band 68917 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 68917 17376) (.leaf 68927 0)) (.fork (.leaf 68947 0) (.leaf 68963 0))) (.fork (.fork (.leaf 68993 6994) (.leaf 69001 14507)) (.fork (.leaf 69011 0) (.leaf 69019 0)))) (.fork (.fork (.fork (.leaf 69029 20109) (.leaf 69031 0)) (.fork (.leaf 69061 19613) (.leaf 69067 0))) (.fork (.fork (.leaf 69073 15876) (.leaf 69109 33016)) (.fork (.leaf 69119 0) (.leaf 69127 0)))))
    (.fork (.fork (.fork (.fork (.leaf 69143 0) (.leaf 69149 588)) (.fork (.leaf 69151 0) (.leaf 69163 0))) (.fork (.fork (.leaf 69191 0) (.leaf 69193 33639)) (.fork (.leaf 69197 28587) (.leaf 69203 0)))) (.fork (.fork (.fork (.leaf 69221 18247) (.leaf 69233 8687)) (.fork (.leaf 69239 0) (.leaf 69247 0))) (.fork (.fork (.leaf 69257 5681) (.leaf 69259 0)) (.fork (.leaf 69263 0) (.leaf 69313 5798))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 69317 7191) (.leaf 69337 19608)) (.fork (.leaf 69341 11203) (.leaf 69371 0))) (.fork (.fork (.leaf 69379 0) (.leaf 69383 0)) (.fork (.leaf 69389 833) (.leaf 69401 25161)))) (.fork (.fork (.fork (.leaf 69403 0) (.leaf 69427 0)) (.fork (.leaf 69431 0) (.leaf 69439 0))) (.fork (.fork (.leaf 69457 33120) (.leaf 69463 0)) (.fork (.leaf 69467 0) (.leaf 69473 14345)))))
    (.fork (.fork (.fork (.fork (.leaf 69481 3185) (.leaf 69491 0)) (.fork (.leaf 69493 19289) (.leaf 69497 8998))) (.fork (.fork (.leaf 69499 0) (.leaf 69539 0)) (.fork (.leaf 69557 25468) (.leaf 69593 8864)))) (.fork (.fork (.fork (.leaf 69623 0) (.leaf 69653 3178)) (.fork (.leaf 69661 1690) (.leaf 69677 4670))) (.fork (.fork (.leaf 69691 0) (.leaf 69697 264)) (.fork (.leaf 69709 8223) (.leaf 69737 8288))))))))) (.fork (.band 69739 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 69739 0) (.leaf 69761 17168)) (.fork (.leaf 69763 0) (.leaf 69767 0))) (.fork (.fork (.leaf 69779 0) (.leaf 69809 22285)) (.fork (.leaf 69821 9461) (.leaf 69827 0)))) (.fork (.fork (.fork (.leaf 69829 15164) (.leaf 69833 12423)) (.fork (.leaf 69847 0) (.leaf 69857 34633))) (.fork (.fork (.leaf 69859 0) (.leaf 69877 2810)) (.fork (.leaf 69899 0) (.leaf 69911 0)))))
    (.fork (.fork (.fork (.fork (.leaf 69929 12936) (.leaf 69931 0)) (.fork (.leaf 69941 24072) (.leaf 69959 0))) (.fork (.fork (.leaf 69991 0) (.leaf 69997 6486)) (.fork (.leaf 70001 18577) (.leaf 70003 0)))) (.fork (.fork (.fork (.leaf 70009 954) (.leaf 70019 0)) (.fork (.leaf 70039 0) (.leaf 70051 0))) (.fork (.fork (.leaf 70061 24065) (.leaf 70067 0)) (.fork (.leaf 70079 0) (.leaf 70099 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 70111 0) (.leaf 70117 19069)) (.fork (.leaf 70121 30241) (.leaf 70123 0))) (.fork (.fork (.leaf 70139 0) (.leaf 70141 28995)) (.fork (.leaf 70157 17778) (.leaf 70163 0)))) (.fork (.fork (.fork (.leaf 70177 12041) (.leaf 70181 13396)) (.fork (.leaf 70183 0) (.leaf 70199 0))) (.fork (.fork (.leaf 70201 13770) (.leaf 70207 0)) (.fork (.leaf 70223 0) (.leaf 70229 34982)))))
    (.fork (.fork (.fork (.fork (.leaf 70237 4575) (.leaf 70241 17494)) (.fork (.leaf 70249 24672) (.leaf 70271 0))) (.fork (.fork (.leaf 70289 8753) (.leaf 70297 31579)) (.fork (.leaf 70309 15518) (.leaf 70313 375)))) (.fork (.fork (.fork (.leaf 70321 25305) (.leaf 70327 0)) (.fork (.leaf 70351 0) (.leaf 70373 12761))) (.fork (.fork (.leaf 70379 0) (.leaf 70381 21957)) (.fork (.leaf 70393 23744) (.leaf 70423 0)))))))) (.band 70429 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 70429 3450) (.leaf 70439 0)) (.fork (.leaf 70451 0) (.leaf 70457 8267))) (.fork (.fork (.leaf 70459 0) (.leaf 70481 30852)) (.fork (.leaf 70487 0) (.leaf 70489 9827)))) (.fork (.fork (.fork (.leaf 70501 8571) (.leaf 70507 0)) (.fork (.leaf 70529 13366) (.leaf 70537 24314))) (.fork (.fork (.leaf 70549 27421) (.leaf 70571 0)) (.fork (.leaf 70573 15855) (.leaf 70583 0)))))
    (.fork (.fork (.fork (.fork (.leaf 70589 25474) (.leaf 70607 0)) (.fork (.leaf 70619 0) (.leaf 70621 12717))) (.fork (.fork (.leaf 70627 0) (.leaf 70639 0)) (.fork (.leaf 70657 4550) (.leaf 70663 0)))) (.fork (.fork (.fork (.leaf 70667 0) (.leaf 70687 0)) (.fork (.leaf 70709 3202) (.leaf 70717 27309))) (.fork (.fork (.leaf 70729 23296) (.leaf 70753 1551)) (.fork (.leaf 70769 12378) (.leaf 70783 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 70793 25108) (.leaf 70823 0)) (.fork (.leaf 70841 30650) (.leaf 70843 0))) (.fork (.fork (.leaf 70849 19892) (.leaf 70853 10547)) (.fork (.leaf 70867 0) (.leaf 70877 32241)))) (.fork (.fork (.fork (.leaf 70879 0) (.leaf 70891 0)) (.fork (.leaf 70901 13645) (.leaf 70913 6577))) (.fork (.fork (.leaf 70919 0) (.leaf 70921 22297)) (.fork (.leaf 70937 9912) (.leaf 70949 3037)))))
    (.fork (.fork (.fork (.fork (.leaf 70951 0) (.leaf 70957 34222)) (.fork (.leaf 70969 1332) (.leaf 70979 0))) (.fork (.fork (.leaf 70981 18946) (.leaf 70991 0)) (.fork (.leaf 70997 13442) (.leaf 70999 0)))) (.fork (.fork (.fork (.leaf 71011 0) (.leaf 71023 0)) (.fork (.leaf 71039 0) (.leaf 71059 0))) (.fork (.fork (.leaf 71069 23564) (.leaf 71081 32533)) (.fork (.leaf 71089 20365) (.leaf 71119 0)))))))))))
    (.fork (.fork (.fork (.band 71129 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 71129 18800) (.leaf 71143 0)) (.fork (.leaf 71147 0) (.leaf 71153 24287))) (.fork (.fork (.leaf 71161 27519) (.leaf 71167 0)) (.fork (.leaf 71171 0) (.leaf 71191 0)))) (.fork (.fork (.fork (.leaf 71209 20966) (.leaf 71233 6929)) (.fork (.leaf 71237 11588) (.leaf 71249 15594))) (.fork (.fork (.leaf 71257 3822) (.leaf 71261 30250)) (.fork (.leaf 71263 0) (.leaf 71287 0)))))
    (.fork (.fork (.fork (.fork (.leaf 71293 35513) (.leaf 71317 15436)) (.fork (.leaf 71327 0) (.leaf 71329 31029))) (.fork (.fork (.leaf 71333 4421) (.leaf 71339 0)) (.fork (.leaf 71341 9038) (.leaf 71347 0)))) (.fork (.fork (.fork (.leaf 71353 26724) (.leaf 71359 0)) (.fork (.leaf 71363 0) (.leaf 71387 0))) (.fork (.fork (.leaf 71389 21390) (.leaf 71399 0)) (.fork (.leaf 71411 0) (.leaf 71413 13300))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 71419 0) (.leaf 71429 5305)) (.fork (.leaf 71437 14067) (.leaf 71443 0))) (.fork (.fork (.leaf 71453 24272) (.leaf 71471 0)) (.fork (.leaf 71473 34242) (.leaf 71479 0)))) (.fork (.fork (.fork (.leaf 71483 0) (.leaf 71503 0)) (.fork (.leaf 71527 0) (.leaf 71537 8015))) (.fork (.fork (.leaf 71549 14770) (.leaf 71551 0)) (.fork (.leaf 71563 0) (.leaf 71569 9084)))))
    (.fork (.fork (.fork (.fork (.leaf 71593 33881) (.leaf 71597 14804)) (.fork (.leaf 71633 35334) (.leaf 71647 0))) (.fork (.fork (.leaf 71663 0) (.leaf 71671 0)) (.fork (.leaf 71693 2526) (.leaf 71699 0)))) (.fork (.fork (.fork (.leaf 71707 0) (.leaf 71711 0)) (.fork (.leaf 71713 9234) (.leaf 71719 0))) (.fork (.fork (.leaf 71741 847) (.leaf 71761 35581)) (.fork (.leaf 71777 22711) (.leaf 71789 29962)))))))) (.band 71807 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 71807 0) (.leaf 71809 7508)) (.fork (.leaf 71821 379) (.leaf 71837 2290))) (.fork (.fork (.leaf 71843 0) (.leaf 71849 28686)) (.fork (.leaf 71861 15927) (.leaf 71867 0)))) (.fork (.fork (.fork (.leaf 71879 0) (.leaf 71881 26173)) (.fork (.leaf 71887 0) (.leaf 71899 0))) (.fork (.fork (.leaf 71909 19272) (.leaf 71917 7684)) (.fork (.leaf 71933 33594) (.leaf 71941 30056)))))
    (.fork (.fork (.fork (.fork (.leaf 71947 0) (.leaf 71963 0)) (.fork (.leaf 71971 0) (.leaf 71983 0))) (.fork (.fork (.leaf 71987 0) (.leaf 71993 27669)) (.fork (.leaf 71999 0) (.leaf 72019 0)))) (.fork (.fork (.fork (.leaf 72031 0) (.leaf 72043 0)) (.fork (.leaf 72047 0) (.leaf 72053 34201))) (.fork (.fork (.leaf 72073 33472) (.leaf 72077 25619)) (.fork (.leaf 72089 26895) (.leaf 72091 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 72101 16908) (.leaf 72103 0)) (.fork (.leaf 72109 29642) (.leaf 72139 0))) (.fork (.fork (.leaf 72161 1634) (.leaf 72167 0)) (.fork (.leaf 72169 3063) (.leaf 72173 8276)))) (.fork (.fork (.fork (.leaf 72211 0) (.leaf 72221 28575)) (.fork (.leaf 72223 0) (.leaf 72227 0))) (.fork (.fork (.leaf 72229 17815) (.leaf 72251 0)) (.fork (.leaf 72253 27170) (.leaf 72269 30062)))))
    (.fork (.fork (.fork (.fork (.leaf 72271 0) (.leaf 72277 20379)) (.fork (.leaf 72287 0) (.leaf 72307 0))) (.fork (.fork (.leaf 72313 6771) (.leaf 72337 22989)) (.fork (.leaf 72341 33031) (.leaf 72353 9449)))) (.fork (.fork (.fork (.leaf 72367 0) (.leaf 72379 0)) (.fork (.leaf 72383 0) (.leaf 72421 24424))) (.fork (.fork (.leaf 72431 0) (.leaf 72461 7273)) (.fork (.leaf 72467 0) (.leaf 72469 24605))))))))) (.fork (.band 72481 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 72481 602) (.leaf 72493 18826)) (.fork (.leaf 72497 32154) (.leaf 72503 0))) (.fork (.fork (.leaf 72533 18754) (.leaf 72547 0)) (.fork (.leaf 72551 0) (.leaf 72559 0)))) (.fork (.fork (.fork (.leaf 72577 18481) (.leaf 72613 21895)) (.fork (.leaf 72617 22676) (.leaf 72623 0))) (.fork (.fork (.leaf 72643 0) (.leaf 72647 0)) (.fork (.leaf 72649 22567) (.leaf 72661 14187)))))
    (.fork (.fork (.fork (.fork (.leaf 72671 0) (.leaf 72673 4708)) (.fork (.leaf 72679 0) (.leaf 72689 33163))) (.fork (.fork (.leaf 72701 28790) (.leaf 72707 0)) (.fork (.leaf 72719 0) (.leaf 72727 0)))) (.fork (.fork (.fork (.leaf 72733 1907) (.leaf 72739 0)) (.fork (.leaf 72763 0) (.leaf 72767 0))) (.fork (.fork (.leaf 72797 19202) (.leaf 72817 23103)) (.fork (.leaf 72823 0) (.leaf 72859 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 72869 35878) (.leaf 72871 0)) (.fork (.leaf 72883 0) (.leaf 72889 5460))) (.fork (.fork (.leaf 72893 23341) (.leaf 72901 270)) (.fork (.leaf 72907 0) (.leaf 72911 0)))) (.fork (.fork (.fork (.leaf 72923 0) (.leaf 72931 0)) (.fork (.leaf 72937 15184) (.leaf 72949 20804))) (.fork (.fork (.leaf 72953 15002) (.leaf 72959 0)) (.fork (.leaf 72973 10511) (.leaf 72977 28996)))))
    (.fork (.fork (.fork (.fork (.leaf 72997 16799) (.leaf 73009 3523)) (.fork (.leaf 73013 34147) (.leaf 73019 0))) (.fork (.fork (.leaf 73037 8417) (.leaf 73039 0)) (.fork (.leaf 73043 0) (.leaf 73061 32983)))) (.fork (.fork (.fork (.leaf 73063 0) (.leaf 73079 0)) (.fork (.leaf 73091 0) (.leaf 73121 20065))) (.fork (.fork (.leaf 73127 0) (.leaf 73133 12003)) (.fork (.leaf 73141 14904) (.leaf 73181 35500)))))))) (.band 73189 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 73189 34426) (.leaf 73237 29707)) (.fork (.leaf 73243 0) (.leaf 73259 0))) (.fork (.fork (.leaf 73277 29506) (.leaf 73291 0)) (.fork (.leaf 73303 0) (.leaf 73309 17501)))) (.fork (.fork (.fork (.leaf 73327 0) (.leaf 73331 0)) (.fork (.leaf 73351 0) (.leaf 73361 19655))) (.fork (.fork (.leaf 73363 0) (.leaf 73369 10536)) (.fork (.leaf 73379 0) (.leaf 73387 0)))))
    (.fork (.fork (.fork (.fork (.leaf 73417 3615) (.leaf 73421 12526)) (.fork (.leaf 73433 7441) (.leaf 73453 32741))) (.fork (.fork (.leaf 73459 0) (.leaf 73471 0)) (.fork (.leaf 73477 12201) (.leaf 73483 0)))) (.fork (.fork (.fork (.leaf 73517 23777) (.leaf 73523 0)) (.fork (.leaf 73529 7636) (.leaf 73547 0))) (.fork (.fork (.leaf 73553 25610) (.leaf 73561 8734)) (.fork (.leaf 73571 0) (.leaf 73583 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 73589 8886) (.leaf 73597 18893)) (.fork (.leaf 73607 0) (.leaf 73609 19219))) (.fork (.fork (.leaf 73613 32297) (.leaf 73637 15760)) (.fork (.leaf 73643 0) (.leaf 73651 0)))) (.fork (.fork (.fork (.leaf 73673 22267) (.leaf 73679 0)) (.fork (.leaf 73681 33827) (.leaf 73693 18575))) (.fork (.fork (.leaf 73699 0) (.leaf 73709 13664)) (.fork (.leaf 73721 5961) (.leaf 73727 0)))))
    (.fork (.fork (.fork (.fork (.leaf 73751 0) (.leaf 73757 25766)) (.fork (.leaf 73771 0) (.leaf 73783 0))) (.fork (.fork (.leaf 73819 0) (.leaf 73823 0)) (.fork (.leaf 73847 0) (.leaf 73849 36098)))) (.fork (.fork (.fork (.leaf 73859 0) (.leaf 73867 0)) (.fork (.leaf 73877 980) (.leaf 73883 0))) (.fork (.fork (.leaf 73897 22367) (.leaf 73907 0)) (.fork (.leaf 73939 0) (.leaf 73943 0)))))))))) (.fork (.fork (.band 73951 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 73951 0) (.leaf 73961 20346)) (.fork (.leaf 73973 17223) (.leaf 73999 0))) (.fork (.fork (.leaf 74017 21577) (.leaf 74021 17653)) (.fork (.leaf 74027 0) (.leaf 74047 0)))) (.fork (.fork (.fork (.leaf 74051 0) (.leaf 74071 0)) (.fork (.leaf 74077 31974) (.leaf 74093 36366))) (.fork (.fork (.leaf 74099 0) (.leaf 74101 12797)) (.fork (.leaf 74131 0) (.leaf 74143 0)))))
    (.fork (.fork (.fork (.fork (.leaf 74149 5770) (.leaf 74159 0)) (.fork (.leaf 74161 17399) (.leaf 74167 0))) (.fork (.fork (.leaf 74177 36784) (.leaf 74189 27897)) (.fork (.leaf 74197 17152) (.leaf 74201 4307)))) (.fork (.fork (.fork (.leaf 74203 0) (.leaf 74209 34649)) (.fork (.leaf 74219 0) (.leaf 74231 0))) (.fork (.fork (.leaf 74257 26231) (.leaf 74279 0)) (.fork (.leaf 74287 0) (.leaf 74293 31261))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 74297 15191) (.leaf 74311 0)) (.fork (.leaf 74317 17263) (.leaf 74323 0))) (.fork (.fork (.leaf 74353 23748) (.leaf 74357 6601)) (.fork (.leaf 74363 0) (.leaf 74377 25887)))) (.fork (.fork (.fork (.leaf 74381 11603) (.leaf 74383 0)) (.fork (.leaf 74411 0) (.leaf 74413 18236))) (.fork (.fork (.leaf 74419 0) (.leaf 74441 9769)) (.fork (.leaf 74449 11080) (.leaf 74453 20450)))))
    (.fork (.fork (.fork (.fork (.leaf 74471 0) (.leaf 74489 13465)) (.fork (.leaf 74507 0) (.leaf 74509 31424))) (.fork (.fork (.leaf 74521 17702) (.leaf 74527 0)) (.fork (.leaf 74531 0) (.leaf 74551 0)))) (.fork (.fork (.fork (.leaf 74561 28252) (.leaf 74567 0)) (.fork (.leaf 74573 4839) (.leaf 74587 0))) (.fork (.fork (.leaf 74597 2202) (.leaf 74609 23864)) (.fork (.leaf 74611 0) (.leaf 74623 0)))))))) (.band 74653 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 74653 6431) (.leaf 74687 0)) (.fork (.leaf 74699 0) (.leaf 74707 0))) (.fork (.fork (.leaf 74713 35983) (.leaf 74717 24415)) (.fork (.leaf 74719 0) (.leaf 74729 20792)))) (.fork (.fork (.fork (.leaf 74731 0) (.leaf 74747 0)) (.fork (.leaf 74759 0) (.leaf 74761 3426))) (.fork (.fork (.leaf 74771 0) (.leaf 74779 0)) (.fork (.leaf 74797 20205) (.leaf 74821 2694)))))
    (.fork (.fork (.fork (.fork (.leaf 74827 0) (.leaf 74831 0)) (.fork (.leaf 74843 0) (.leaf 74857 1368))) (.fork (.fork (.leaf 74861 31447) (.leaf 74869 21076)) (.fork (.leaf 74873 30727) (.leaf 74887 0)))) (.fork (.fork (.fork (.leaf 74891 0) (.leaf 74897 14902)) (.fork (.leaf 74903 0) (.leaf 74923 0))) (.fork (.fork (.leaf 74929 11253) (.leaf 74933 27304)) (.fork (.leaf 74941 9491) (.leaf 74959 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 75011 0) (.leaf 75013 17036)) (.fork (.leaf 75017 23205) (.leaf 75029 35285))) (.fork (.fork (.leaf 75037 1754) (.leaf 75041 16891)) (.fork (.leaf 75079 0) (.leaf 75083 0)))) (.fork (.fork (.fork (.leaf 75109 6398) (.leaf 75133 15758)) (.fork (.leaf 75149 35924) (.leaf 75161 12629))) (.fork (.fork (.leaf 75167 0) (.leaf 75169 867)) (.fork (.leaf 75181 34252) (.leaf 75193 16069)))))
    (.fork (.fork (.fork (.fork (.leaf 75209 27927) (.leaf 75211 0)) (.fork (.leaf 75217 8010) (.leaf 75223 0))) (.fork (.fork (.leaf 75227 0) (.leaf 75239 0)) (.fork (.leaf 75253 33764) (.leaf 75269 21979)))) (.fork (.fork (.fork (.leaf 75277 1399) (.leaf 75289 26038)) (.fork (.leaf 75307 0) (.leaf 75323 0))) (.fork (.fork (.leaf 75329 15538) (.leaf 75337 22071)) (.fork (.leaf 75347 0) (.leaf 75353 34629))))))))) (.fork (.band 75367 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 75367 0) (.leaf 75377 32543)) (.fork (.leaf 75389 15398) (.leaf 75391 0))) (.fork (.fork (.leaf 75401 24929) (.leaf 75403 0)) (.fork (.leaf 75407 0) (.leaf 75431 0)))) (.fork (.fork (.fork (.leaf 75437 27807) (.leaf 75479 0)) (.fork (.leaf 75503 0) (.leaf 75511 0))) (.fork (.fork (.leaf 75521 32242) (.leaf 75527 0)) (.fork (.leaf 75533 29118) (.leaf 75539 0)))))
    (.fork (.fork (.fork (.fork (.leaf 75541 22305) (.leaf 75553 35424)) (.fork (.leaf 75557 14777) (.leaf 75571 0))) (.fork (.fork (.leaf 75577 24658) (.leaf 75583 0)) (.fork (.leaf 75611 0) (.leaf 75617 18350)))) (.fork (.fork (.fork (.leaf 75619 0) (.leaf 75629 37677)) (.fork (.leaf 75641 18979) (.leaf 75653 34736))) (.fork (.fork (.leaf 75659 0) (.leaf 75679 0)) (.fork (.leaf 75683 0) (.leaf 75689 28349))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 75703 0) (.leaf 75707 0)) (.fork (.leaf 75709 30003) (.leaf 75721 34454))) (.fork (.fork (.leaf 75731 0) (.leaf 75743 0)) (.fork (.leaf 75767 0) (.leaf 75773 10129)))) (.fork (.fork (.fork (.leaf 75781 22994) (.leaf 75787 0)) (.fork (.leaf 75793 4808) (.leaf 75797 4274))) (.fork (.fork (.leaf 75821 16267) (.leaf 75833 5297)) (.fork (.leaf 75853 26992) (.leaf 75869 10714)))))
    (.fork (.fork (.fork (.fork (.leaf 75883 0) (.leaf 75913 30138)) (.fork (.leaf 75931 0) (.leaf 75937 36530))) (.fork (.fork (.leaf 75941 28863) (.leaf 75967 0)) (.fork (.leaf 75979 0) (.leaf 75983 0)))) (.fork (.fork (.fork (.leaf 75989 21010) (.leaf 75991 0)) (.fork (.leaf 75997 3331) (.leaf 76001 36997))) (.fork (.fork (.leaf 76003 0) (.leaf 76031 0)) (.fork (.leaf 76039 0) (.leaf 76079 0)))))))) (.fork (.band 76081 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 76081 13104) (.leaf 76091 0)) (.fork (.leaf 76099 0) (.leaf 76103 0))) (.fork (.fork (.leaf 76123 0) (.leaf 76129 32348)) (.fork (.leaf 76147 0) (.leaf 76157 19288)))) (.fork (.fork (.fork (.leaf 76159 0) (.leaf 76163 0)) (.fork (.leaf 76207 0) (.leaf 76213 873))) (.fork (.fork (.leaf 76231 0) (.leaf 76243 0)) (.fork (.leaf 76249 36072) (.leaf 76253 34975)))))
    (.fork (.fork (.fork (.fork (.leaf 76259 0) (.leaf 76261 26617)) (.fork (.leaf 76283 0) (.leaf 76289 28781))) (.fork (.fork (.leaf 76303 0) (.leaf 76333 1611)) (.fork (.leaf 76343 0) (.leaf 76367 0)))) (.fork (.fork (.fork (.leaf 76369 2228) (.leaf 76379 0)) (.fork (.leaf 76387 0) (.leaf 76403 0))) (.fork (.fork (.leaf 76421 3929) (.leaf 76423 0)) (.fork (.leaf 76441 391) (.leaf 76463 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 76471 0) (.leaf 76481 34035)) (.fork (.leaf 76487 0) (.leaf 76493 34372))) (.fork (.fork (.leaf 76507 0) (.leaf 76511 0)) (.fork (.leaf 76519 0) (.leaf 76537 8042)))) (.fork (.fork (.fork (.leaf 76541 21496) (.leaf 76543 0)) (.fork (.leaf 76561 11664) (.leaf 76579 0))) (.fork (.fork (.leaf 76597 1957) (.leaf 76603 0)) (.fork (.leaf 76607 0) (.leaf 76631 0)))))
    (.fork (.fork (.fork (.fork (.leaf 76649 11985) (.leaf 76651 0)) (.fork (.leaf 76667 0) (.leaf 76673 28974))) (.fork (.fork (.leaf 76679 0) (.leaf 76697 29861)) (.fork (.leaf 76717 15115) (.leaf 76733 38228)))) (.fork (.fork (.fork (.leaf 76753 9226) (.leaf 76757 35577)) (.fork (.leaf 76771 0) (.leaf 76777 23133))) (.fork (.fork (.leaf 76781 24849) (.leaf 76801 3061)) (.fork (.leaf 76819 0) (.leaf 76829 23021)))))))) (.band 76831 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 76831 0) (.leaf 76837 35998)) (.fork (.leaf 76847 0) (.leaf 76871 0))) (.fork (.fork (.leaf 76873 6383) (.leaf 76883 0)) (.fork (.leaf 76907 0) (.leaf 76913 877)))) (.fork (.fork (.fork (.leaf 76919 0) (.leaf 76943 0)) (.fork (.leaf 76949 12196) (.leaf 76961 24137))) (.fork (.fork (.leaf 76963 0) (.leaf 76991 0)) (.fork (.leaf 77003 0) (.leaf 77017 5302)))))
    (.fork (.fork (.fork (.fork (.leaf 77023 0) (.leaf 77029 20033)) (.fork (.leaf 77041 37241) (.leaf 77047 0))) (.fork (.fork (.leaf 77069 34471) (.leaf 77081 30059)) (.fork (.leaf 77093 1619) (.leaf 77101 18853)))) (.fork (.fork (.fork (.leaf 77137 24874) (.leaf 77141 9565)) (.fork (.leaf 77153 3167) (.leaf 77167 0))) (.fork (.fork (.leaf 77171 0) (.leaf 77191 0)) (.fork (.leaf 77201 3949) (.leaf 77213 17561))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 77237 15526) (.leaf 77239 0)) (.fork (.leaf 77243 0) (.leaf 77249 22015))) (.fork (.fork (.leaf 77261 20967) (.leaf 77263 0)) (.fork (.leaf 77267 0) (.leaf 77269 11164)))) (.fork (.fork (.fork (.leaf 77279 0) (.leaf 77291 0)) (.fork (.leaf 77317 6685) (.leaf 77323 0))) (.fork (.fork (.leaf 77339 0) (.leaf 77347 0)) (.fork (.leaf 77351 0) (.leaf 77359 0)))))
    (.fork (.fork (.fork (.fork (.leaf 77369 4528) (.leaf 77377 622)) (.fork (.leaf 77383 0) (.leaf 77417 30543))) (.fork (.fork (.leaf 77419 0) (.leaf 77431 0)) (.fork (.leaf 77447 0) (.leaf 77471 0)))) (.fork (.fork (.fork (.leaf 77477 34780) (.leaf 77479 0)) (.fork (.leaf 77489 3352) (.leaf 77491 0))) (.fork (.fork (.leaf 77509 10316) (.leaf 77513 24905)) (.fork (.leaf 77521 20327) (.leaf 77527 0)))))))))))))
    (.fork (.fork (.fork (.fork (.band 77543 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 77543 0) (.leaf 77549 21241)) (.fork (.leaf 77551 0) (.leaf 77557 10274))) (.fork (.fork (.leaf 77563 0) (.leaf 77569 32549)) (.fork (.leaf 77573 13673) (.leaf 77587 0)))) (.fork (.fork (.fork (.leaf 77591 0) (.leaf 77611 0)) (.fork (.leaf 77617 26166) (.leaf 77621 33392))) (.fork (.fork (.leaf 77641 3177) (.leaf 77647 0)) (.fork (.leaf 77659 0) (.leaf 77681 33845)))))
    (.fork (.fork (.fork (.fork (.leaf 77687 0) (.leaf 77689 2910)) (.fork (.leaf 77699 0) (.leaf 77711 0))) (.fork (.fork (.leaf 77713 20865) (.leaf 77719 0)) (.fork (.leaf 77723 0) (.leaf 77731 0)))) (.fork (.fork (.fork (.leaf 77743 0) (.leaf 77747 0)) (.fork (.leaf 77761 14978) (.leaf 77773 2399))) (.fork (.fork (.leaf 77783 0) (.leaf 77797 22392)) (.fork (.leaf 77801 36207) (.leaf 77813 37227))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 77839 0) (.leaf 77849 1006)) (.fork (.leaf 77863 0) (.leaf 77867 0))) (.fork (.fork (.leaf 77893 22826) (.leaf 77899 0)) (.fork (.leaf 77929 17853) (.leaf 77933 4621)))) (.fork (.fork (.fork (.leaf 77951 0) (.leaf 77969 883)) (.fork (.leaf 77977 8566) (.leaf 77983 0))) (.fork (.fork (.leaf 77999 0) (.leaf 78007 0)) (.fork (.leaf 78017 25874) (.leaf 78031 0)))))
    (.fork (.fork (.fork (.fork (.leaf 78041 24877) (.leaf 78049 15284)) (.fork (.leaf 78059 0) (.leaf 78079 0))) (.fork (.fork (.leaf 78101 1425) (.leaf 78121 32027)) (.fork (.leaf 78137 13362) (.leaf 78139 0)))) (.fork (.fork (.fork (.leaf 78157 36803) (.leaf 78163 0)) (.fork (.leaf 78167 0) (.leaf 78173 14393))) (.fork (.fork (.leaf 78179 0) (.leaf 78191 0)) (.fork (.leaf 78193 37018) (.leaf 78203 0)))))))) (.band 78229 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 78229 10720) (.leaf 78233 37235)) (.fork (.leaf 78241 3926) (.leaf 78259 0))) (.fork (.fork (.leaf 78277 37454) (.leaf 78283 0)) (.fork (.leaf 78301 21828) (.leaf 78307 0)))) (.fork (.fork (.fork (.leaf 78311 0) (.leaf 78317 6652)) (.fork (.leaf 78341 34690) (.leaf 78347 0))) (.fork (.fork (.leaf 78367 0) (.leaf 78401 280)) (.fork (.leaf 78427 0) (.leaf 78437 5908)))))
    (.fork (.fork (.fork (.fork (.leaf 78439 0) (.leaf 78467 0)) (.fork (.leaf 78479 0) (.leaf 78487 0))) (.fork (.fork (.leaf 78497 8316) (.leaf 78509 38125)) (.fork (.leaf 78511 0) (.leaf 78517 33208)))) (.fork (.fork (.fork (.leaf 78539 0) (.leaf 78541 15994)) (.fork (.leaf 78553 2411) (.leaf 78569 12066))) (.fork (.fork (.leaf 78571 0) (.leaf 78577 30463)) (.fork (.leaf 78583 0) (.leaf 78593 11927))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 78607 0) (.leaf 78623 0)) (.fork (.leaf 78643 0) (.leaf 78649 29776))) (.fork (.fork (.leaf 78653 4244) (.leaf 78691 0)) (.fork (.leaf 78697 12751) (.leaf 78707 0)))) (.fork (.fork (.fork (.leaf 78713 33189) (.leaf 78721 7455)) (.fork (.leaf 78737 20035) (.leaf 78779 0))) (.fork (.fork (.leaf 78781 25923) (.leaf 78787 0)) (.fork (.leaf 78791 0) (.leaf 78797 2588)))))
    (.fork (.fork (.fork (.fork (.leaf 78803 0) (.leaf 78809 26402)) (.fork (.leaf 78823 0) (.leaf 78839 0))) (.fork (.fork (.leaf 78853 36532) (.leaf 78857 25531)) (.fork (.leaf 78877 628) (.leaf 78887 0)))) (.fork (.fork (.fork (.leaf 78889 24243) (.leaf 78893 17462)) (.fork (.leaf 78901 35807) (.leaf 78919 0))) (.fork (.fork (.leaf 78929 20578) (.leaf 78941 9741)) (.fork (.leaf 78977 19674) (.leaf 78979 0))))))))) (.fork (.band 78989 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 78989 36766) (.leaf 79031 0)) (.fork (.leaf 79039 0) (.leaf 79043 0))) (.fork (.fork (.leaf 79063 0) (.leaf 79087 0)) (.fork (.leaf 79103 0) (.leaf 79111 0)))) (.fork (.fork (.fork (.leaf 79133 27611) (.leaf 79139 0)) (.fork (.leaf 79147 0) (.leaf 79151 0))) (.fork (.fork (.leaf 79153 1160) (.leaf 79159 0)) (.fork (.leaf 79181 22317) (.leaf 79187 0)))))
    (.fork (.fork (.fork (.fork (.leaf 79193 22033) (.leaf 79201 1435)) (.fork (.leaf 79229 20594) (.leaf 79231 0))) (.fork (.fork (.leaf 79241 8207) (.leaf 79259 0)) (.fork (.leaf 79273 30772) (.leaf 79279 0)))) (.fork (.fork (.fork (.leaf 79283 0) (.leaf 79301 17076)) (.fork (.leaf 79309 29955) (.leaf 79319 0))) (.fork (.fork (.leaf 79333 37207) (.leaf 79337 25638)) (.fork (.leaf 79349 4797) (.leaf 79357 9730))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 79367 0) (.leaf 79379 0)) (.fork (.leaf 79393 22811) (.leaf 79397 34262))) (.fork (.fork (.leaf 79399 0) (.leaf 79411 0)) (.fork (.leaf 79423 0) (.leaf 79427 0)))) (.fork (.fork (.fork (.leaf 79433 4588) (.leaf 79451 0)) (.fork (.leaf 79481 9477) (.leaf 79493 20302))) (.fork (.fork (.leaf 79531 0) (.leaf 79537 23210)) (.fork (.leaf 79549 31876) (.leaf 79559 0)))))
    (.fork (.fork (.fork (.fork (.leaf 79561 39272) (.leaf 79579 0)) (.fork (.leaf 79589 1645) (.leaf 79601 399))) (.fork (.fork (.leaf 79609 8488) (.leaf 79613 31925)) (.fork (.leaf 79621 31316) (.leaf 79627 0)))) (.fork (.fork (.fork (.leaf 79631 0) (.leaf 79633 39501)) (.fork (.leaf 79657 37808) (.leaf 79669 1520))) (.fork (.fork (.leaf 79687 0) (.leaf 79691 0)) (.fork (.leaf 79693 18369) (.leaf 79697 22103)))))))) (.band 79699 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 79699 0) (.leaf 79757 36172)) (.fork (.leaf 79769 15099) (.leaf 79777 5433))) (.fork (.fork (.leaf 79801 9642) (.leaf 79811 0)) (.fork (.leaf 79813 23491) (.leaf 79817 19502)))) (.fork (.fork (.fork (.leaf 79823 0) (.leaf 79829 21991)) (.fork (.leaf 79841 30935) (.leaf 79843 0))) (.fork (.fork (.leaf 79847 0) (.leaf 79861 29273)) (.fork (.leaf 79867 0) (.leaf 79873 24872)))))
    (.fork (.fork (.fork (.fork (.leaf 79889 28459) (.leaf 79901 17826)) (.fork (.leaf 79903 0) (.leaf 79907 0))) (.fork (.fork (.leaf 79939 0) (.leaf 79943 0)) (.fork (.leaf 79967 0) (.leaf 79973 30496)))) (.fork (.fork (.fork (.leaf 79979 0) (.leaf 79987 0)) (.fork (.leaf 79997 13974) (.leaf 79999 0))) (.fork (.fork (.leaf 80021 22061) (.leaf 80039 0)) (.fork (.leaf 80051 0) (.leaf 80071 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 80077 7729) (.leaf 80107 0)) (.fork (.leaf 80111 0) (.leaf 80141 19877))) (.fork (.fork (.leaf 80147 0) (.leaf 80149 22453)) (.fork (.leaf 80153 30022) (.leaf 80167 0)))) (.fork (.fork (.fork (.leaf 80173 35449) (.leaf 80177 17226)) (.fork (.leaf 80191 0) (.leaf 80207 0))) (.fork (.fork (.leaf 80209 6061) (.leaf 80221 37191)) (.fork (.leaf 80231 0) (.leaf 80233 33454)))))
    (.fork (.fork (.fork (.fork (.leaf 80239 0) (.leaf 80251 0)) (.fork (.leaf 80263 0) (.leaf 80273 33986))) (.fork (.fork (.leaf 80279 0) (.leaf 80287 0)) (.fork (.leaf 80309 26288) (.leaf 80317 13150)))) (.fork (.fork (.fork (.leaf 80329 17400) (.leaf 80341 30524)) (.fork (.leaf 80347 0) (.leaf 80363 0))) (.fork (.fork (.leaf 80369 7110) (.leaf 80387 0)) (.fork (.leaf 80407 0) (.leaf 80429 1418)))))))))) (.fork (.fork (.band 80447 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 80447 0) (.leaf 80449 4695)) (.fork (.leaf 80471 0) (.leaf 80473 14713))) (.fork (.fork (.leaf 80489 28157) (.leaf 80491 0)) (.fork (.leaf 80513 37546) (.leaf 80527 0)))) (.fork (.fork (.fork (.leaf 80537 29852) (.leaf 80557 13022)) (.fork (.leaf 80567 0) (.leaf 80599 0))) (.fork (.fork (.leaf 80603 0) (.leaf 80611 0)) (.fork (.leaf 80621 3820) (.leaf 80627 0)))))
    (.fork (.fork (.fork (.fork (.leaf 80629 3955) (.leaf 80651 0)) (.fork (.leaf 80657 284) (.leaf 80669 14574))) (.fork (.fork (.leaf 80671 0) (.leaf 80677 37581)) (.fork (.leaf 80681 16193) (.leaf 80683 0)))) (.fork (.fork (.fork (.leaf 80687 0) (.leaf 80701 27980)) (.fork (.leaf 80713 6441) (.leaf 80737 17910))) (.fork (.fork (.leaf 80747 0) (.leaf 80749 39229)) (.fork (.leaf 80761 37578) (.leaf 80777 36691))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 80779 0) (.leaf 80783 0)) (.fork (.leaf 80789 25641) (.leaf 80803 0))) (.fork (.fork (.leaf 80809 12342) (.leaf 80819 0)) (.fork (.leaf 80831 0) (.leaf 80833 17212)))) (.fork (.fork (.fork (.leaf 80849 23832) (.leaf 80863 0)) (.fork (.leaf 80897 23895) (.leaf 80909 23026))) (.fork (.fork (.leaf 80911 0) (.leaf 80917 11210)) (.fork (.leaf 80923 0) (.leaf 80929 17194)))))
    (.fork (.fork (.fork (.fork (.leaf 80933 31177) (.leaf 80953 36646)) (.fork (.leaf 80963 0) (.leaf 80989 18888))) (.fork (.fork (.leaf 81001 3182) (.leaf 81013 30102)) (.fork (.leaf 81017 4279) (.leaf 81019 0)))) (.fork (.fork (.fork (.leaf 81023 0) (.leaf 81031 0)) (.fork (.leaf 81041 24159) (.leaf 81043 0))) (.fork (.fork (.leaf 81047 0) (.leaf 81049 15720)) (.fork (.leaf 81071 0) (.leaf 81077 15869)))))))) (.band 81083 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 81083 0) (.leaf 81097 7710)) (.fork (.leaf 81101 7668) (.leaf 81119 0))) (.fork (.fork (.leaf 81131 0) (.leaf 81157 20130)) (.fork (.leaf 81163 0) (.leaf 81173 13146)))) (.fork (.fork (.fork (.leaf 81181 26760) (.leaf 81197 25053)) (.fork (.leaf 81199 0) (.leaf 81203 0))) (.fork (.fork (.leaf 81223 0) (.leaf 81233 31826)) (.fork (.leaf 81239 0) (.leaf 81281 35775)))))
    (.fork (.fork (.fork (.fork (.leaf 81283 0) (.leaf 81293 16053)) (.fork (.leaf 81299 0) (.leaf 81307 0))) (.fork (.fork (.leaf 81331 0) (.leaf 81343 0)) (.fork (.leaf 81349 14332) (.leaf 81353 32306)))) (.fork (.fork (.fork (.leaf 81359 0) (.leaf 81371 0)) (.fork (.leaf 81373 17025) (.leaf 81401 22496))) (.fork (.fork (.leaf 81409 638) (.leaf 81421 17427)) (.fork (.leaf 81439 0) (.leaf 81457 24540))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 81463 0) (.leaf 81509 22576)) (.fork (.leaf 81517 29330) (.leaf 81527 0))) (.fork (.fork (.leaf 81533 19303) (.leaf 81547 0)) (.fork (.leaf 81551 0) (.leaf 81553 7496)))) (.fork (.fork (.fork (.leaf 81559 0) (.leaf 81563 0)) (.fork (.leaf 81569 3036) (.leaf 81611 0))) (.fork (.fork (.leaf 81619 0) (.leaf 81629 26817)) (.fork (.leaf 81637 34264) (.leaf 81647 0)))))
    (.fork (.fork (.fork (.fork (.leaf 81649 32951) (.leaf 81667 0)) (.fork (.leaf 81671 0) (.leaf 81677 30549))) (.fork (.fork (.leaf 81689 26556) (.leaf 81701 11206)) (.fork (.leaf 81703 0) (.leaf 81707 0)))) (.fork (.fork (.fork (.leaf 81727 0) (.leaf 81737 37853)) (.fork (.leaf 81749 12374) (.leaf 81761 18553))) (.fork (.fork (.leaf 81769 13800) (.leaf 81773 24414)) (.fork (.leaf 81799 0) (.leaf 81817 9339))))))))) (.fork (.band 81839 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 81839 0) (.leaf 81847 0)) (.fork (.leaf 81853 37022) (.leaf 81869 12812))) (.fork (.fork (.leaf 81883 0) (.leaf 81899 0)) (.fork (.leaf 81901 3161) (.leaf 81919 0)))) (.fork (.fork (.fork (.leaf 81929 16052) (.leaf 81931 0)) (.fork (.leaf 81937 32011) (.leaf 81943 0))) (.fork (.fork (.leaf 81953 36680) (.leaf 81967 0)) (.fork (.leaf 81971 0) (.leaf 81973 29469)))))
    (.fork (.fork (.fork (.fork (.leaf 82003 0) (.leaf 82007 0)) (.fork (.leaf 82009 32228) (.leaf 82013 405))) (.fork (.fork (.leaf 82021 5449) (.leaf 82031 0)) (.fork (.leaf 82037 23497) (.leaf 82039 0)))) (.fork (.fork (.fork (.leaf 82051 0) (.leaf 82067 0)) (.fork (.leaf 82073 7498) (.leaf 82129 30569))) (.fork (.fork (.leaf 82139 0) (.leaf 82141 13929)) (.fork (.leaf 82153 2704) (.leaf 82163 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 82171 0) (.leaf 82183 0)) (.fork (.leaf 82189 30901) (.leaf 82193 25977))) (.fork (.fork (.leaf 82207 0) (.leaf 82217 1836)) (.fork (.leaf 82219 0) (.leaf 82223 0)))) (.fork (.fork (.fork (.leaf 82231 0) (.leaf 82237 31342)) (.fork (.leaf 82241 31947) (.leaf 82261 18873))) (.fork (.fork (.leaf 82267 0) (.leaf 82279 0)) (.fork (.leaf 82301 8711) (.leaf 82307 0)))))
    (.fork (.fork (.fork (.fork (.leaf 82339 0) (.leaf 82349 17069)) (.fork (.leaf 82351 0) (.leaf 82361 23882))) (.fork (.fork (.leaf 82373 41043) (.leaf 82387 0)) (.fork (.leaf 82393 32608) (.leaf 82421 29683)))) (.fork (.fork (.fork (.leaf 82457 29926) (.leaf 82463 0)) (.fork (.leaf 82469 24712) (.leaf 82471 0))) (.fork (.fork (.leaf 82483 0) (.leaf 82487 0)) (.fork (.leaf 82493 2648) (.leaf 82499 0)))))))) (.fork (.band 82507 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 82507 0) (.leaf 82529 21630)) (.fork (.leaf 82531 0) (.leaf 82549 12002))) (.fork (.fork (.leaf 82559 0) (.leaf 82561 26149)) (.fork (.leaf 82567 0) (.leaf 82571 0)))) (.fork (.fork (.fork (.leaf 82591 0) (.leaf 82601 17112)) (.fork (.leaf 82609 15579) (.leaf 82613 29420))) (.fork (.fork (.leaf 82619 0) (.leaf 82633 35544)) (.fork (.leaf 82651 0) (.leaf 82657 14640)))))
    (.fork (.fork (.fork (.fork (.leaf 82699 0) (.leaf 82721 40842)) (.fork (.leaf 82723 0) (.leaf 82727 0))) (.fork (.fork (.leaf 82729 29592) (.leaf 82757 24017)) (.fork (.leaf 82759 0) (.leaf 82763 0)))) (.fork (.fork (.fork (.leaf 82781 38397) (.leaf 82787 0)) (.fork (.leaf 82793 14335) (.leaf 82799 0))) (.fork (.fork (.leaf 82811 0) (.leaf 82813 30793)) (.fork (.leaf 82837 16486) (.leaf 82847 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 82883 0) (.leaf 82889 34636)) (.fork (.leaf 82891 0) (.leaf 82903 0))) (.fork (.fork (.leaf 82913 1679) (.leaf 82939 0)) (.fork (.leaf 82963 0) (.leaf 82981 19199)))) (.fork (.fork (.fork (.leaf 82997 35440) (.leaf 83003 0)) (.fork (.leaf 83009 19226) (.leaf 83023 0))) (.fork (.fork (.leaf 83047 0) (.leaf 83059 0)) (.fork (.leaf 83063 0) (.leaf 83071 0)))))
    (.fork (.fork (.fork (.fork (.leaf 83077 39665) (.leaf 83089 10820)) (.fork (.leaf 83093 24644) (.leaf 83101 40319))) (.fork (.fork (.leaf 83117 37146) (.leaf 83137 36564)) (.fork (.leaf 83177 23191) (.leaf 83203 0)))) (.fork (.fork (.fork (.leaf 83207 0) (.leaf 83219 0)) (.fork (.leaf 83221 27008) (.leaf 83227 0))) (.fork (.fork (.leaf 83231 0) (.leaf 83233 4913)) (.fork (.leaf 83243 0) (.leaf 83257 11433)))))))) (.band 83267 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 83267 0) (.leaf 83269 19439)) (.fork (.leaf 83273 1554) (.leaf 83299 0))) (.fork (.fork (.leaf 83311 0) (.leaf 83339 0)) (.fork (.leaf 83341 9065) (.leaf 83357 913)))) (.fork (.fork (.fork (.leaf 83383 0) (.leaf 83389 5309)) (.fork (.leaf 83399 0) (.leaf 83401 3928))) (.fork (.fork (.leaf 83407 0) (.leaf 83417 39340)) (.fork (.leaf 83423 0) (.leaf 83431 0)))))
    (.fork (.fork (.fork (.fork (.leaf 83437 38131) (.leaf 83443 0)) (.fork (.leaf 83449 2485) (.leaf 83459 0))) (.fork (.fork (.leaf 83471 0) (.leaf 83477 2043)) (.fork (.leaf 83497 12796) (.leaf 83537 20812)))) (.fork (.fork (.fork (.leaf 83557 13878) (.leaf 83561 29110)) (.fork (.leaf 83563 0) (.leaf 83579 0))) (.fork (.fork (.leaf 83591 0) (.leaf 83597 10255)) (.fork (.leaf 83609 34039) (.leaf 83617 3297))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 83621 8391) (.leaf 83639 0)) (.fork (.leaf 83641 409) (.leaf 83653 33543))) (.fork (.fork (.leaf 83663 0) (.leaf 83689 9759)) (.fork (.leaf 83701 7572) (.leaf 83717 17960)))) (.fork (.fork (.fork (.leaf 83719 0) (.leaf 83737 20351)) (.fork (.leaf 83761 17995) (.leaf 83773 15667))) (.fork (.fork (.leaf 83777 5218) (.leaf 83791 0)) (.fork (.leaf 83813 19858) (.leaf 83833 9733)))))
    (.fork (.fork (.fork (.fork (.leaf 83843 0) (.leaf 83857 22552)) (.fork (.leaf 83869 26430) (.leaf 83873 15118))) (.fork (.fork (.leaf 83891 0) (.leaf 83903 0)) (.fork (.leaf 83911 0) (.leaf 83921 37750)))) (.fork (.fork (.fork (.leaf 83933 31141) (.leaf 83939 0)) (.fork (.leaf 83969 35694) (.leaf 83983 0))) (.fork (.fork (.leaf 83987 0) (.leaf 84011 0)) (.fork (.leaf 84017 17929) (.leaf 84047 0))))))))))))
    (.fork (.fork (.fork (.band 84053 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 84053 31001) (.leaf 84059 0)) (.fork (.leaf 84061 26102) (.leaf 84067 0))) (.fork (.fork (.leaf 84089 917) (.leaf 84121 27149)) (.fork (.leaf 84127 0) (.leaf 84131 0)))) (.fork (.fork (.fork (.leaf 84137 22812) (.leaf 84143 0)) (.fork (.leaf 84163 0) (.leaf 84179 0))) (.fork (.fork (.leaf 84181 37446) (.leaf 84191 0)) (.fork (.leaf 84199 0) (.leaf 84211 0)))))
    (.fork (.fork (.fork (.fork (.leaf 84221 22943) (.leaf 84223 0)) (.fork (.leaf 84229 4760) (.leaf 84239 0))) (.fork (.fork (.leaf 84247 0) (.leaf 84263 0)) (.fork (.leaf 84299 0) (.leaf 84307 0)))) (.fork (.fork (.fork (.leaf 84313 31910) (.leaf 84317 32920)) (.fork (.leaf 84319 0) (.leaf 84347 0))) (.fork (.fork (.leaf 84349 16557) (.leaf 84377 40109)) (.fork (.leaf 84389 4947) (.leaf 84391 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 84401 8667) (.leaf 84407 0)) (.fork (.leaf 84421 30964) (.leaf 84431 0))) (.fork (.fork (.leaf 84437 5709) (.leaf 84443 0)) (.fork (.leaf 84449 20749) (.leaf 84457 27846)))) (.fork (.fork (.fork (.leaf 84463 0) (.leaf 84467 0)) (.fork (.leaf 84481 4131) (.leaf 84499 0))) (.fork (.fork (.leaf 84503 0) (.leaf 84509 36783)) (.fork (.leaf 84521 38456) (.leaf 84523 0)))))
    (.fork (.fork (.fork (.fork (.leaf 84533 20246) (.leaf 84551 0)) (.fork (.leaf 84559 0) (.leaf 84589 33539))) (.fork (.fork (.leaf 84629 18385) (.leaf 84631 0)) (.fork (.leaf 84649 14283) (.leaf 84653 41395)))) (.fork (.fork (.fork (.leaf 84659 0) (.leaf 84673 1770)) (.fork (.leaf 84691 0) (.leaf 84697 21247))) (.fork (.fork (.leaf 84701 33541) (.leaf 84713 38615)) (.fork (.leaf 84719 0) (.leaf 84731 0)))))))) (.band 84737 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 84737 36790) (.leaf 84751 0)) (.fork (.leaf 84761 42055) (.leaf 84787 0))) (.fork (.fork (.leaf 84793 19726) (.leaf 84809 35007)) (.fork (.leaf 84811 0) (.leaf 84827 0)))) (.fork (.fork (.fork (.leaf 84857 11601) (.leaf 84859 0)) (.fork (.leaf 84869 39034) (.leaf 84871 0))) (.fork (.fork (.leaf 84913 16093) (.leaf 84919 0)) (.fork (.leaf 84947 0) (.leaf 84961 36715)))))
    (.fork (.fork (.fork (.fork (.leaf 84967 0) (.leaf 84977 25388)) (.fork (.leaf 84979 0) (.leaf 84991 0))) (.fork (.fork (.leaf 85009 17814) (.leaf 85021 652)) (.fork (.leaf 85027 0) (.leaf 85037 9521)))) (.fork (.fork (.fork (.leaf 85049 2221) (.leaf 85061 38424)) (.fork (.leaf 85081 38301) (.leaf 85087 0))) (.fork (.fork (.leaf 85091 0) (.leaf 85093 17880)) (.fork (.leaf 85103 0) (.leaf 85109 20233))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 85121 19145) (.leaf 85133 17237)) (.fork (.leaf 85147 0) (.leaf 85159 0))) (.fork (.fork (.leaf 85193 923) (.leaf 85199 0)) (.fork (.leaf 85201 18831) (.leaf 85213 13723)))) (.fork (.fork (.fork (.leaf 85223 0) (.leaf 85229 26963)) (.fork (.leaf 85237 40633) (.leaf 85243 0))) (.fork (.fork (.leaf 85247 0) (.leaf 85259 0)) (.fork (.leaf 85297 17142) (.leaf 85303 0)))))
    (.fork (.fork (.fork (.fork (.leaf 85313 36521) (.leaf 85331 0)) (.fork (.leaf 85333 37374) (.leaf 85361 41617))) (.fork (.fork (.leaf 85363 0) (.leaf 85369 32866)) (.fork (.leaf 85381 41960) (.leaf 85411 0)))) (.fork (.fork (.fork (.leaf 85427 0) (.leaf 85429 15100)) (.fork (.leaf 85439 0) (.leaf 85447 0))) (.fork (.fork (.leaf 85451 0) (.leaf 85453 3333)) (.fork (.leaf 85469 13852) (.leaf 85487 0))))))))) (.fork (.band 85513 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 85513 22655) (.leaf 85517 22426)) (.fork (.leaf 85523 0) (.leaf 85531 0))) (.fork (.fork (.leaf 85549 7457) (.leaf 85571 0)) (.fork (.leaf 85577 13216) (.leaf 85597 13679)))) (.fork (.fork (.fork (.leaf 85601 35209) (.leaf 85607 0)) (.fork (.leaf 85619 0) (.leaf 85621 35134))) (.fork (.fork (.leaf 85627 0) (.leaf 85639 0)) (.fork (.leaf 85643 0) (.leaf 85661 22718)))))
    (.fork (.fork (.fork (.fork (.leaf 85667 0) (.leaf 85669 13644)) (.fork (.leaf 85691 0) (.leaf 85703 0))) (.fork (.fork (.leaf 85711 0) (.leaf 85717 26162)) (.fork (.leaf 85733 28080) (.leaf 85751 0)))) (.fork (.fork (.fork (.leaf 85781 29284) (.leaf 85793 37314)) (.fork (.leaf 85817 34773) (.leaf 85819 0))) (.fork (.fork (.leaf 85829 10391) (.leaf 85831 0)) (.fork (.leaf 85837 22713) (.leaf 85843 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 85847 0) (.leaf 85853 42780)) (.fork (.leaf 85889 10295) (.leaf 85903 0))) (.fork (.fork (.leaf 85909 23023) (.leaf 85931 0)) (.fork (.leaf 85933 927) (.leaf 85991 0)))) (.fork (.fork (.fork (.leaf 85999 0) (.leaf 86011 0)) (.fork (.leaf 86017 29693) (.leaf 86027 0))) (.fork (.fork (.leaf 86029 19396) (.leaf 86069 28471)) (.fork (.leaf 86077 12203) (.leaf 86083 0)))))
    (.fork (.fork (.fork (.fork (.leaf 86111 0) (.leaf 86113 415)) (.fork (.leaf 86117 28844) (.leaf 86131 0))) (.fork (.fork (.leaf 86137 12246) (.leaf 86143 0)) (.fork (.leaf 86161 25490) (.leaf 86171 0)))) (.fork (.fork (.fork (.leaf 86179 0) (.leaf 86183 0)) (.fork (.leaf 86197 13293) (.leaf 86201 1468))) (.fork (.fork (.leaf 86209 20039) (.leaf 86239 0)) (.fork (.leaf 86243 0) (.leaf 86249 12952)))))))) (.band 86257 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 86257 35542) (.leaf 86263 0)) (.fork (.leaf 86269 21832) (.leaf 86287 0))) (.fork (.fork (.leaf 86291 0) (.leaf 86293 31814)) (.fork (.leaf 86297 21104) (.leaf 86311 0)))) (.fork (.fork (.fork (.leaf 86323 0) (.leaf 86341 41986)) (.fork (.leaf 86351 0) (.leaf 86353 34009))) (.fork (.fork (.leaf 86357 15059) (.leaf 86369 30893)) (.fork (.leaf 86371 0) (.leaf 86381 26953)))))
    (.fork (.fork (.fork (.fork (.leaf 86389 34932) (.leaf 86399 0)) (.fork (.leaf 86413 5209) (.leaf 86423 0))) (.fork (.fork (.leaf 86441 37405) (.leaf 86453 25365)) (.fork (.leaf 86461 17351) (.leaf 86467 0)))) (.fork (.fork (.fork (.leaf 86477 35216) (.leaf 86491 0)) (.fork (.leaf 86501 21178) (.leaf 86509 38639))) (.fork (.fork (.leaf 86531 0) (.leaf 86533 8966)) (.fork (.leaf 86539 0) (.leaf 86561 38208))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 86573 4002) (.leaf 86579 0)) (.fork (.leaf 86587 0) (.leaf 86599 0))) (.fork (.fork (.leaf 86627 0) (.leaf 86629 21261)) (.fork (.leaf 86677 28582) (.leaf 86689 8186)))) (.fork (.fork (.fork (.leaf 86693 13409) (.leaf 86711 0)) (.fork (.leaf 86719 0) (.leaf 86729 11272))) (.fork (.fork (.leaf 86743 0) (.leaf 86753 20731)) (.fork (.leaf 86767 0) (.leaf 86771 0)))))
    (.fork (.fork (.fork (.fork (.leaf 86783 0) (.leaf 86813 32823)) (.fork (.leaf 86837 42811) (.leaf 86843 0))) (.fork (.fork (.leaf 86851 0) (.leaf 86857 43099)) (.fork (.leaf 86861 30322) (.leaf 86869 10941)))) (.fork (.fork (.fork (.leaf 86923 0) (.leaf 86927 0)) (.fork (.leaf 86929 38180) (.leaf 86939 0))) (.fork (.fork (.leaf 86951 0) (.leaf 86959 0)) (.fork (.leaf 86969 37332) (.leaf 86981 40422)))))))))) (.fork (.fork (.band 86993 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 86993 11518) (.leaf 87011 0)) (.fork (.leaf 87013 27992) (.leaf 87037 6082))) (.fork (.fork (.leaf 87041 21834) (.leaf 87049 933)) (.fork (.leaf 87071 0) (.leaf 87083 0)))) (.fork (.fork (.fork (.leaf 87103 0) (.leaf 87107 0)) (.fork (.leaf 87119 0) (.leaf 87121 15977))) (.fork (.fork (.leaf 87133 5977) (.leaf 87149 14989)) (.fork (.leaf 87151 0) (.leaf 87179 0)))))
    (.fork (.fork (.fork (.fork (.leaf 87181 19174) (.leaf 87187 0)) (.fork (.leaf 87211 0) (.leaf 87221 6209))) (.fork (.fork (.leaf 87223 0) (.leaf 87251 0)) (.fork (.leaf 87253 32853) (.leaf 87257 20925)))) (.fork (.fork (.fork (.leaf 87277 21077) (.leaf 87281 38167)) (.fork (.leaf 87293 16088) (.leaf 87299 0))) (.fork (.fork (.leaf 87313 26720) (.leaf 87317 12720)) (.fork (.leaf 87323 0) (.leaf 87337 12875))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 87359 0) (.leaf 87383 0)) (.fork (.leaf 87403 0) (.leaf 87407 0))) (.fork (.fork (.leaf 87421 18646) (.leaf 87427 0)) (.fork (.leaf 87433 13054) (.leaf 87443 0)))) (.fork (.fork (.fork (.leaf 87473 26062) (.leaf 87481 19852)) (.fork (.leaf 87491 0) (.leaf 87509 19875))) (.fork (.fork (.leaf 87511 0) (.leaf 87517 19823)) (.fork (.leaf 87523 0) (.leaf 87539 0)))))
    (.fork (.fork (.fork (.fork (.leaf 87541 9403) (.leaf 87547 0)) (.fork (.leaf 87553 1220) (.leaf 87557 27506))) (.fork (.fork (.leaf 87559 0) (.leaf 87583 0)) (.fork (.leaf 87587 0) (.leaf 87589 41078)))) (.fork (.fork (.fork (.leaf 87613 2093) (.leaf 87623 0)) (.fork (.leaf 87629 35514) (.leaf 87631 0))) (.fork (.fork (.leaf 87641 17469) (.leaf 87643 0)) (.fork (.leaf 87649 662) (.leaf 87671 0)))))))) (.band 87679 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 87679 0) (.leaf 87683 0)) (.fork (.leaf 87691 0) (.leaf 87697 9777))) (.fork (.fork (.leaf 87701 10108) (.leaf 87719 0)) (.fork (.leaf 87721 36970) (.leaf 87739 0)))) (.fork (.fork (.fork (.leaf 87743 0) (.leaf 87751 0)) (.fork (.leaf 87767 0) (.leaf 87793 35201))) (.fork (.fork (.leaf 87797 937) (.leaf 87803 0)) (.fork (.leaf 87811 0) (.leaf 87833 36933)))))
    (.fork (.fork (.fork (.fork (.leaf 87853 1482) (.leaf 87869 40879)) (.fork (.leaf 87877 38617) (.leaf 87881 42393))) (.fork (.fork (.leaf 87887 0) (.leaf 87911 0)) (.fork (.leaf 87917 22145) (.leaf 87931 0)))) (.fork (.fork (.fork (.leaf 87943 0) (.leaf 87959 0)) (.fork (.leaf 87961 9237) (.leaf 87973 14415))) (.fork (.fork (.leaf 87977 32397) (.leaf 87991 0)) (.fork (.leaf 88001 8401) (.leaf 88003 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 88007 0) (.leaf 88019 0)) (.fork (.leaf 88037 32321) (.leaf 88069 6985))) (.fork (.fork (.leaf 88079 0) (.leaf 88093 28173)) (.fork (.leaf 88117 12888) (.leaf 88129 17972)))) (.fork (.fork (.fork (.leaf 88169 8657) (.leaf 88177 37656)) (.fork (.leaf 88211 0) (.leaf 88223 0))) (.fork (.fork (.leaf 88237 25913) (.leaf 88241 21166)) (.fork (.leaf 88259 0) (.leaf 88261 11375)))))
    (.fork (.fork (.fork (.fork (.leaf 88289 20863) (.leaf 88301 26104)) (.fork (.leaf 88321 12275) (.leaf 88327 0))) (.fork (.fork (.leaf 88337 13457) (.leaf 88339 0)) (.fork (.leaf 88379 0) (.leaf 88397 18771)))) (.fork (.fork (.fork (.leaf 88411 0) (.leaf 88423 0)) (.fork (.leaf 88427 0) (.leaf 88463 0))) (.fork (.fork (.leaf 88469 39586) (.leaf 88471 0)) (.fork (.leaf 88493 2559) (.leaf 88499 0))))))))) (.fork (.band 88513 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 88513 12428) (.leaf 88523 0)) (.fork (.leaf 88547 0) (.leaf 88589 3971))) (.fork (.fork (.leaf 88591 0) (.leaf 88607 0)) (.fork (.leaf 88609 31028) (.leaf 88643 0)))) (.fork (.fork (.fork (.leaf 88651 0) (.leaf 88657 34954)) (.fork (.leaf 88661 9898) (.leaf 88663 0))) (.fork (.fork (.leaf 88667 0) (.leaf 88681 24224)) (.fork (.leaf 88721 25444) (.leaf 88729 1074)))))
    (.fork (.fork (.fork (.fork (.leaf 88741 35149) (.leaf 88747 0)) (.fork (.leaf 88771 0) (.leaf 88789 2107))) (.fork (.fork (.leaf 88793 25642) (.leaf 88799 0)) (.fork (.leaf 88801 32694) (.leaf 88807 0)))) (.fork (.fork (.fork (.leaf 88811 0) (.leaf 88813 29505)) (.fork (.leaf 88817 19337) (.leaf 88819 0))) (.fork (.fork (.leaf 88843 0) (.leaf 88853 25344)) (.fork (.leaf 88861 6435) (.leaf 88867 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 88873 31167) (.leaf 88883 0)) (.fork (.leaf 88897 14637) (.leaf 88903 0))) (.fork (.fork (.leaf 88919 0) (.leaf 88937 32255)) (.fork (.leaf 88951 0) (.leaf 88969 21228)))) (.fork (.fork (.fork (.leaf 88993 15881) (.leaf 88997 25252)) (.fork (.leaf 89003 0) (.leaf 89009 27656))) (.fork (.fork (.leaf 89017 6406) (.leaf 89021 11517)) (.fork (.leaf 89041 12267) (.leaf 89051 0)))))
    (.fork (.fork (.fork (.fork (.leaf 89057 32889) (.leaf 89069 8195)) (.fork (.leaf 89071 0) (.leaf 89083 0))) (.fork (.fork (.leaf 89087 0) (.leaf 89101 20106)) (.fork (.leaf 89107 0) (.leaf 89113 37676)))) (.fork (.fork (.fork (.leaf 89119 0) (.leaf 89123 0)) (.fork (.leaf 89137 38847) (.leaf 89153 32261))) (.fork (.fork (.leaf 89189 23955) (.leaf 89203 0)) (.fork (.leaf 89209 7891) (.leaf 89213 29230)))))))) (.fork (.band 89227 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 89227 0) (.leaf 89231 0)) (.fork (.leaf 89237 32243) (.leaf 89261 19910))) (.fork (.fork (.leaf 89269 16170) (.leaf 89273 15147)) (.fork (.leaf 89293 21098) (.leaf 89303 0)))) (.fork (.fork (.fork (.leaf 89317 37572) (.leaf 89329 13021)) (.fork (.leaf 89363 0) (.leaf 89371 0))) (.fork (.fork (.leaf 89381 22929) (.leaf 89387 0)) (.fork (.leaf 89393 17663) (.leaf 89399 0)))))
    (.fork (.fork (.fork (.fork (.leaf 89413 15393) (.leaf 89417 22429)) (.fork (.leaf 89431 0) (.leaf 89443 0))) (.fork (.fork (.leaf 89449 25339) (.leaf 89459 0)) (.fork (.leaf 89477 17980) (.leaf 89491 0)))) (.fork (.fork (.fork (.leaf 89501 8980) (.leaf 89513 44422)) (.fork (.leaf 89519 0) (.leaf 89521 30339))) (.fork (.fork (.leaf 89527 0) (.leaf 89533 3305)) (.fork (.leaf 89561 38134) (.leaf 89563 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 89567 0) (.leaf 89591 0)) (.fork (.leaf 89597 19178) (.leaf 89599 0))) (.fork (.fork (.leaf 89603 0) (.leaf 89611 0)) (.fork (.leaf 89627 0) (.leaf 89633 33852)))) (.fork (.fork (.fork (.leaf 89653 25960) (.leaf 89657 16792)) (.fork (.leaf 89659 0) (.leaf 89669 35251))) (.fork (.fork (.leaf 89671 0) (.leaf 89681 947)) (.fork (.leaf 89689 39967) (.leaf 89753 18750)))))
    (.fork (.fork (.fork (.fork (.leaf 89759 0) (.leaf 89767 0)) (.fork (.leaf 89779 0) (.leaf 89783 0))) (.fork (.fork (.leaf 89797 43485) (.leaf 89809 15724)) (.fork (.leaf 89819 0) (.leaf 89821 9174)))) (.fork (.fork (.fork (.leaf 89833 18403) (.leaf 89839 0)) (.fork (.leaf 89849 39469) (.leaf 89867 0))) (.fork (.fork (.leaf 89891 0) (.leaf 89897 26861)) (.fork (.leaf 89899 0) (.leaf 89909 28029)))))))) (.band 89917 (.fork (.fork (.fork (.fork (.fork (.leaf 89917 1529) (.leaf 89923 0)) (.fork (.leaf 89939 0) (.leaf 89959 0))) (.fork (.fork (.leaf 89963 0) (.leaf 89977 41227)) (.fork (.leaf 89983 0) (.fork (.leaf 89989 32466) (.leaf 90001 300)))))
    (.fork (.fork (.fork (.leaf 90007 0) (.leaf 90011 0)) (.fork (.leaf 90017 44096) (.leaf 90019 0))) (.fork (.fork (.leaf 90023 0) (.leaf 90031 0)) (.fork (.leaf 90053 39844) (.fork (.leaf 90059 0) (.leaf 90067 0))))))
    (.fork (.fork (.fork (.fork (.leaf 90071 0) (.leaf 90073 6077)) (.fork (.leaf 90089 42339) (.leaf 90107 0))) (.fork (.fork (.leaf 90121 32744) (.leaf 90127 0)) (.fork (.leaf 90149 34099) (.fork (.leaf 90163 0) (.leaf 90173 43876)))))
    (.fork (.fork (.fork (.leaf 90187 0) (.leaf 90191 0)) (.fork (.leaf 90197 36592) (.leaf 90199 0))) (.fork (.fork (.leaf 90203 0) (.leaf 90217 8839)) (.fork (.leaf 90227 0) (.fork (.leaf 90239 0) (.leaf 90247 0))))))))))))))))

def clean (g : ℕ) :=
  let M := (1 <<< g) - 1
  M ^^^ (M &&& (1 ||| table.block g))

def pop (w : ℕ) := ((List.range 16).map (fun r => classWord w 3989 r % 65535)).sum

def atMost (w k : ℕ) := pop (w % (1 <<< (k+1)))

def scan (g t : ℕ) : Bool :=
  let w := clean g
  (g<63813) && (List.range (g / 2048 + 1)).all fun j =>
    t ≤ atMost w (1024*j) + atMost w (g-1-1024*j-1024)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem mass_ok : table.mass % prodOddTree 16 1 45123 = 0 := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem audit_ok : table.audit = true := by decide +kernel

private theorem stripe_hit (q b : ℕ) (hq : 0 < q) (hb : b < 63813) :
    (stripe q <<< (b%q)).testBit b = true := by
  have pos : 1 < 2^q := Nat.one_lt_two_pow (by omega)
  have geom (k : ℕ) : pack q (range k)*(2^q-1) = 2^(q*k)-1 := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      have add : pack q (range (k+1)) = pack q (range k)+2^(q*k) := by
        simp [pack,sum_range_succ]
      rw [add, Nat.add_mul, ih, Nat.mul_succ, pow_add, Nat.mul_sub, Nat.mul_one]
      have h1 : 0 < 2^(q*k) := Nat.two_pow_pos _
      have h2 := Nat.mul_le_mul_left (2^(q*k)) pos.le
      omega
  rw [stripe,Nat.one_shiftLeft,Nat.one_shiftLeft,← geom,Nat.mul_div_cancel _ (by omega),
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,pack_bits q hq]
  exact ⟨Nat.mod_le _ _,b/q,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb.le)),
    by have := Nat.mod_add_div b q; omega⟩

private theorem inert {q g b : ℕ} (hp : Nat.Prime q) (hq : q%4=3)
    (eq : (g:ZMod q)^2 + (b:ZMod q)^2 = 0) : g%q=0 ∧ b%q=0 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have gz : (g:ZMod q)=0 := by
    by_contra ng
    have bz : (b:ZMod q)≠0 := by
      intro bz
      simp [bz,ng] at eq
    have pg := ZMod.pow_card_sub_one_eq_one ng
    have pb := ZMod.pow_card_sub_one_eq_one bz
    have e : q-1 = 2*(2*(q/4)+1) := by omega
    rw [e,pow_mul] at pg pb
    rw [eq_neg_of_add_eq_zero_left eq,neg_pow, pb, Odd.neg_one_pow (by exact ⟨q/4,rfl⟩)] at pg
    have two : ((2:ℕ):ZMod q) = 0 := by push_cast; linear_combination -pg
    have h := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp two)
    omega
  have bz : (b:ZMod q)=0 := by simpa [gz] using eq
  simpa only [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] using And.intro gz bz

private theorem strike_hit {q r g b : ℕ} (hp : Nat.Prime q) (hb : b < 63813)
    (hok : (Book.leaf q r).audit = true) (hd : q ∣ g^2+b^2) :
    (strike g q r).testBit b = true := by
  let _ : Fact q.Prime := ⟨hp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have h := stripe_hit q b hp.pos hb
  have good := (Bool.and_eq_true (testPrime q) (if r == 0 then q % 4 == 3 else (r*r+1)%q == 0)).mp hok
  by_cases hr : r=0
  · have hq : q%4=3 := by simpa [hr] using good.2
    obtain ⟨gz,bz⟩ := inert hp hq eq
    simpa [strike,hr,gz,bz] using h
  have a : (r*r+1)%q=0 := by simpa [hr] using good.2
  have z := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_iff_mod_eq_zero.mpr a)
  push_cast at z
  have hits : ((b:ZMod q)-↑(r*g:ℕ)) * ((b:ZMod q)+↑(r*g:ℕ)) = 0 := by
    push_cast
    linear_combination eq - (g:ZMod q)^2 * z
  simp only [strike, beq_iff_eq, hr, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
  rcases mul_eq_zero.mp hits with x|x
  · have hit : b%q = r*g%q := (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp x)
    exact Or.inl (hit ▸ h)
  · have hit : q ∣ b+r*g := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add]; exact x)
    have sum := Nat.mod_eq_zero_of_dvd hit
    rw [Nat.add_mod] at sum
    have hu := Nat.mod_lt b hp.pos
    have hv := Nat.mod_lt (r*g) hp.pos
    rcases le_or_gt q (b%q + r*g%q) with hh|hh
    · rw [Nat.mod_eq_sub_mod hh,Nat.mod_eq_of_lt (by omega)] at sum
      exact Or.inr ((show b%q = q-r*g%q by omega) ▸ h)
    · rw [Nat.mod_eq_of_lt hh] at sum
      exact Or.inl ((show b%q = r*g%q by omega) ▸ h)

private theorem blocks {q g b : ℕ} (hp : Nat.Prime q) (hb : b < 63813)
    (hd : q ∣ g^2+b^2) (sq : q^2 ≤ 2*g^2) (t : Book) (valid : t.audit = true) (div : q ∣ t.mass) :
    t.low ≤ q ∧ (t.block g).testBit b = true := by
  induction t with
  | leaf p r =>
    have eq := hp.dvd_of_dvd_pow (m:=p) (n:=90247/(p-1)) div
    have pp : Nat.Prime p := testPrime_sound (Bool.and_eq_true _ _ |>.mp valid).1
    have sq : q=p := (pp.eq_one_or_self_of_dvd q eq).resolve_left hp.ne_one
    subst p
    exact ⟨le_rfl,strike_hit hp hb valid hd⟩
  | fork l r li ri =>
    rw [Book.block,Nat.testBit_or,Bool.or_eq_true]
    obtain ⟨al,ar⟩ := Bool.and_eq_true _ _ |>.mp valid
    rcases hp.dvd_mul.mp div with d|d
    · obtain ⟨cut,hit⟩ := li al d
      exact ⟨(min_le_left _ _).trans cut,Or.inl hit⟩
    · obtain ⟨cut,hit⟩ := ri ar d
      exact ⟨(min_le_right _ _).trans cut,Or.inr hit⟩
  | band start a ih =>
    simp only [Book.audit,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨cut,hit⟩ := ih valid.2 div
    have le := valid.1.trans cut
    have test := (Nat.pow_le_pow_left le 2).trans sq
    exact ⟨le,by rw [Book.block,if_pos test]; exact hit⟩

private def B (g : ℕ) := (range g).filter (fun b => (clean g).testBit b)

private theorem in_B {b g : ℕ} : b ∈ B g ↔ (clean g).testBit b = true := by
  rw [B,mem_filter,mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  by_contra! hs
  simp [clean,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,Nat.not_lt.mpr hs] at h

private theorem legs {g b : ℕ} (hb : b ∈ B g) : 0 < b ∧ b < g := by
  refine ⟨?_,mem_range.mp (mem_filter.mp hb).1⟩
  have h := in_B.mp hb
  by_contra! bad
  have bz : b=0 := by omega
  subst b
  rw [clean,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_one_zero] at h
  simp at h

private theorem survives {g b : ℕ} (hg : g < 63813) (hb : b ∈ B g)
    (q : ℕ) (hp : q.Prime) (odd : q ≠ 2) (sq : q^2 ≤ 2*g^2) : ¬ q ∣ g^2+b^2 := by
  intro hd
  have low : q ≤ 90247 := by
    nlinarith [Nat.mul_self_le_mul_self (show g ≤ 63812 by omega)]
  have ht := blocks hp ((legs hb).2.trans hg) hd sq table audit_ok
      (dvd_trans (prime_dvd_oddProd hp odd low) (Nat.dvd_iff_mod_eq_zero.mpr mass_ok))
  have h := in_B.mp hb
  rw [clean,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,ht.2] at h
  simp at h

private theorem counted {g : ℕ} (hg : g < 63813) (k : ℕ) :
    atMost (clean g) k = ((B g).filter (fun b => b ≤ k)).card := by
  let S := (B g).filter (fun b => b ≤ k)
  have sm : S.card < 65535 := by
    have h : S ⊆ range g := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card h).trans_lt (by rw [card_range]; omega)
  have cap : ∀ i∈S, i<16*3989 := by
    intro i hi
    have := (legs (mem_filter.mp hi).1).2
    omega
  have bits : ∀ i, ((clean g) % (1 <<< (k+1))).testBit i = true ↔ i∈S := by
    intro i
    simp only [S,mem_filter,in_B,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.lt_succ_iff,and_comm]
  have part := card_eq_sum_card_fiberwise (s := S) (t := range 16) (f := fun i => i%16)
    (by intro i _; exact mem_range.mpr (Nat.mod_lt _ (by decide)))
  change _ = S.card
  unfold atMost pop
  rw [part, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  congr 1
  apply List.map_congr_left
  exact fun r hr => class_count S r (List.mem_range.mp hr) bits cap sm

private theorem price {g t : ℕ} (ok : scan g t = true)
    {X Y k : ℕ} (gx : g < X) (xy : X ≤ Y) (kX : k < X) :
    (t+2*g - (2*Y+5)) ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3 := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨hg,rows⟩ := ok
  have bound (a d : ℕ) (short : a ≤ d) (together : g ≤ a+d) :
      t ≤ ((B g).filter (fun b => b ≤ a)).card + ((B g).filter (fun b => b ≤ d)).card := by
    let j := min a (g/2) / 1024
    have hj : j < g/2048+1 := by unfold j; omega
    have cut := rows j (List.mem_range.mpr hj)
    rw [counted hg, counted hg] at cut
    refine cut.trans (Nat.add_le_add (card_le_card ?_) (card_le_card ?_))
    · intro b hb
      obtain ⟨ib,bb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨ib,by dsimp [j] at bb; omega⟩
    · intro b hb
      obtain ⟨ib,bb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨ib,by dsimp [j] at bb; omega⟩
  rcases le_total k (X-1-k) with lt|gt
  · have := bound _ _ lt (by omega); omega
  · have := bound _ _ gt (by omega); omega

private theorem find?_eq_some_of_nodup {α : Type*} (l : List (Nat × α)) (hnd : (l.map Prod.fst).Nodup)
    {x : Nat × α} (hx : x ∈ l) : l.find? (fun p => p.1 == x.1) = some x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [List.find?]
    · have hne : y.1 ≠ x.1 := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map_of_mem hmem
      have hbeq : (y.1 == x.1) = false := beq_false_of_ne hne
      simp [List.find?, hbeq, ih hnd.2 hmem]

private def gain (Y : ℕ) (r : ℕ × ℕ) := r.2 + 2*r.1 - (2*Y + 5)

private def eligible (L : List (ℕ × ℕ)) (X : ℕ) := L.filter (fun t => t.1 < X)

private def enough (L : List (ℕ × ℕ)) : Bool :=
  (List.range 399).all fun i =>
    let X := 12822 + 128*i
    let Y := min 63813 (X+126)
    3*Y < ((eligible L X).map (gain Y)).sum

private def Valid (L : List (ℕ × ℕ)) := ∀ r ∈ L, scan r.1 r.2 = true

private theorem rowList (L : List (ℕ × ℕ)) (ok : L.all (fun r => scan r.1 r.2) = true) :
    Valid L := List.all_eq_true.mp ok

private theorem join (L R : List (ℕ × ℕ)) (left : Valid L) (right : Valid R) :
    Valid (L ++ R) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (left t) (right t)

set_option maxRecDepth 65536 in
private theorem allBoards (L : List (ℕ × ℕ)) (valid : Valid L) (nd : (L.map Prod.fst).Nodup)
    (budget : enough L = true) {n : ℕ} (hn : 12822 ≤ n) (hi : n ≤ 63813) (he : Even n)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  let _ : NeZero n := ⟨by omega⟩
  let i := (n-12822)/128
  let X := 12822 + 128*i
  let Y := min 63813 (X+126)
  have x0 : 3 < X := by dsimp [X]; omega
  have lo : X ≤ n := by dsimp [X,i]; omega
  have high : n ≤ Y := by obtain ⟨j,hj⟩ := he; dsimp [Y,X,i]; omega
  let R := eligible L X
  let G := (R.map Prod.fst).toFinset
  let fl := fun g => ((R.find? (fun r => r.1 == g)).map (gain Y)).getD 0
  have sub : R.Sublist L := List.filter_sublist
  have nodup : (R.map Prod.fst).Nodup := nd.sublist (sub.map _)
  have fl_eq (r : ℕ × ℕ) (hr : r ∈ R) : fl r.1 = gain Y r := by
    simp [fl,find?_eq_some_of_nodup R nodup hr]
  have has (g : ℕ) (hg : g ∈ G) :
      g < X ∧ g < 63813 ∧ ∃ t, scan g t = true ∧ fl g = gain Y (g,t) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    have ok := valid r (sub.subset hr)
    have lk : r.1 < 63813 := by
      simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1
    exact ⟨of_decide_eq_true (List.mem_filter.mp hr).2,lk,r.2,ok,fl_eq r hr⟩
  have more : 3*Y < ∑ g ∈ G, fl g := by
    have limit : i ∈ List.range 399 := List.mem_range.mpr (by dsimp [i]; omega)
    have h : 3*Y < (R.map (gain Y)).sum := of_decide_eq_true (List.all_eq_true.mp budget i limit)
    dsimp only [G]
    rw [List.sum_toFinset _ nodup,List.map_map]
    have e : R.map ((fun g => fl g) ∘ Prod.fst) = R.map (gain Y) :=
      List.map_congr_left (fun r hr => fl_eq r hr)
    rw [e]
    exact h
  obtain ⟨x,s,hleg,hmore⟩ := H2IntervalCertificate.sieved_interval x0 lo high G B fl
    (fun g hg => (has g hg).1)
    (fun _ _ _ hb => legs hb) (fun g hg _ hb => survives (has g hg).2.1 hb)
    (by
      intro g hg k hk
      obtain ⟨gx,_,t,ok,he⟩ := has g hg
      rw [he]
      exact price ok gx (lo.trans high) hk) more p turn
  classical
  have hit : ∃ y ∈ s, 4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
    by_contra! fail
    have bounded := Finset.sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [Finset.sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (hleg y hy).1, (hleg y hy).2, gain⟩

private def part0 : List (ℕ × ℕ) := [(12580, 2517), (12610, 2602), (12640, 2366), (12665, 2389), (12680, 2378), (12695, 2310), (12700, 2340), (12710, 2322)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked0 : Valid part0 := rowList part0 (by decide +kernel)
private def part8 : List (ℕ × ℕ) := [(12715, 2278), (12725, 2266), (12730, 2166), (12745, 2262), (12755, 2270), (12760, 2273), (12770, 2328), (12785, 2287)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked8 : Valid part8 := rowList part8 (by decide +kernel)
private def part16 : List (ℕ × ℕ) := [(12790, 2361), (12800, 2422), (12805, 2522), (12815, 2122), (12820, 2393), (12920, 2474), (12935, 2507), (12940, 2451)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked16 : Valid part16 := rowList part16 (by decide +kernel)
private def part24 : List (ℕ × ℕ) := [(13000, 2697), (13040, 2493), (13060, 2471), (13120, 2565), (13130, 2654), (13190, 2430), (13240, 2533), (13280, 2540)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked24 : Valid part24 := rowList part24 (by decide +kernel)
private def part32 : List (ℕ × ℕ) := [(13325, 2642), (13330, 2346), (13390, 2616), (13430, 2561), (13450, 2459), (13460, 2561), (13505, 2531), (13520, 2843)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked32 : Valid part32 := rowList part32 (by decide +kernel)
private def part40 : List (ℕ × ℕ) := [(13540, 2546), (13550, 2515), (13600, 2756), (13660, 2576), (13690, 2581), (13700, 2618), (13715, 2659), (13780, 2883)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked40 : Valid part40 := rowList part40 (by decide +kernel)
private def part48 : List (ℕ × ℕ) := [(13820, 2582), (13835, 2517), (13840, 2660), (13900, 2602), (13910, 2789), (13940, 2788), (13960, 2602), (14065, 2612)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked48 : Valid part48 := rowList part48 (by decide +kernel)
private def part56 : List (ℕ × ℕ) := [(14090, 2614), (14095, 2542), (14170, 2844), (14180, 2662), (14195, 2652), (14200, 2653), (14240, 2755), (14300, 2614)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked56 : Valid part56 := rowList part56 (by decide +kernel)
private def part64 : List (ℕ × ℕ) := [(14320, 2745), (14330, 2603), (14365, 2965), (14450, 2860), (14470, 2680), (14480, 2737), (14500, 2822), (14530, 2710)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked64 : Valid part64 := rowList part64 (by decide +kernel)
private def part72 : List (ℕ × ℕ) := [(14590, 2692), (14600, 2752), (14690, 2940), (14705, 2857), (14710, 2703), (14755, 2892), (14800, 2856), (14830, 2730)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked72 : Valid part72 := rowList part72 (by decide +kernel)
private def part80 : List (ℕ × ℕ) := [(14860, 2804), (14885, 2923), (14950, 2871), (14960, 2780), (14990, 2728), (15080, 3227), (15100, 2810), (15110, 2837)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked80 : Valid part80 := rowList part80 (by decide +kernel)
private def part88 : List (ℕ × ℕ) := [(15215, 2876), (15220, 2845), (15230, 2823), (15250, 2868), (15340, 3113), (15370, 2958), (15380, 2821), (15440, 2979)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked88 : Valid part88 := rowList part88 (by decide +kernel)
private def part96 : List (ℕ × ℕ) := [(15460, 2871), (15490, 2845), (15500, 2782), (15560, 2965), (15625, 2815), (15635, 2805), (15665, 3054), (15725, 3081)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked96 : Valid part96 := rowList part96 (by decide +kernel)
private def part104 : List (ℕ × ℕ) := [(15740, 2895), (15760, 2990), (15850, 2906), (15860, 3289), (15880, 3015), (15980, 3118), (16000, 3011), (16010, 2946)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked104 : Valid part104 := rowList part104 (by decide +kernel)
private def part112 : List (ℕ × ℕ) := [(16040, 3041), (16120, 3199), (16130, 2974), (16145, 2861), (16235, 3055), (16250, 3260), (16270, 2967), (16360, 3104)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked112 : Valid part112 := rowList part112 (by decide +kernel)
private def part120 : List (ℕ × ℕ) := [(16400, 3160), (16405, 3127), (16480, 3085), (16490, 3257), (16510, 3223), (16580, 3073), (16600, 3112), (16630, 3040)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked120 : Valid part120 := rowList part120 (by decide +kernel)
private def part128 : List (ℕ × ℕ) := [(16640, 3417), (16705, 3256), (16745, 3187), (16780, 3104), (16880, 3228), (16900, 3415), (16915, 3196), (16960, 3254)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked128 : Valid part128 := rowList part128 (by decide +kernel)
private def part136 : List (ℕ × ℕ) := [(17000, 3367), (17030, 3401), (17095, 3313), (17140, 3205), (17170, 3333), (17225, 3340), (17260, 3225), (17300, 3220)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked136 : Valid part136 := rowList part136 (by decide +kernel)
private def part144 : List (ℕ × ℕ) := [(17410, 3192), (17420, 3420), (17425, 3352), (17485, 3371), (17510, 3321), (17540, 3262), (17615, 3405), (17660, 3295)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked144 : Valid part144 := rowList part144 (by decide +kernel)
private def part152 : List (ℕ × ℕ) := [(17680, 3834), (17690, 3425), (17800, 3383), (17810, 3585), (17840, 3351), (17900, 3268), (17935, 3309), (18005, 3515)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked152 : Valid part152 := rowList part152 (by decide +kernel)
private def part160 : List (ℕ × ℕ) := [(18020, 3611), (18065, 3174), (18070, 3507), (18160, 3383), (18190, 3429), (18265, 3508), (18320, 3421), (18395, 3520)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked160 : Valid part160 := rowList part160 (by decide +kernel)
private def part168 : List (ℕ × ℕ) := [(18415, 3377), (18440, 3448), (18460, 3703), (18530, 3614), (18560, 3523), (18640, 3523), (18680, 3557), (18685, 3379)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked168 : Valid part168 := rowList part168 (by decide +kernel)
private def part176 : List (ℕ × ℕ) := [(18785, 3892), (18800, 3438), (18820, 3516), (18850, 3817), (18940, 3486), (18955, 3606), (18980, 3882), (19045, 3597)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked176 : Valid part176 := rowList part176 (by decide +kernel)
private def part184 : List (ℕ × ℕ) := [(19160, 3556), (19175, 3605), (19210, 3772), (19240, 4022), (19280, 3648), (19340, 3604), (19370, 3838), (19450, 3583)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked184 : Valid part184 := rowList part184 (by decide +kernel)
private def part192 : List (ℕ × ℕ) := [(19465, 3664), (19520, 3714), (19550, 3623), (19630, 3828), (19720, 4052), (19730, 3588), (19760, 3870), (19825, 3864)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked192 : Valid part192 := rowList part192 (by decide +kernel)
private def part200 : List (ℕ × ℕ) := [(19955, 3848), (19960, 3719), (19975, 3666), (20060, 3900), (20080, 3712), (20110, 3616), (20150, 3897), (20215, 3837)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked200 : Valid part200 := rowList part200 (by decide +kernel)
private def part208 : List (ℕ × ℕ) := [(20315, 3820), (20345, 3912), (20360, 3757), (20410, 4064), (20485, 3910), (20540, 4055), (20600, 3785), (20605, 4007)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked208 : Valid part208 := rowList part208 (by decide +kernel)
private def part216 : List (ℕ × ℕ) := [(20735, 3716), (20740, 4114), (20800, 4261), (20840, 3801), (20870, 3793), (20980, 3906), (20995, 4132), (21080, 4064)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked216 : Valid part216 := rowList part216 (by decide +kernel)
private def part224 : List (ℕ × ℕ) := [(21125, 4003), (21130, 3826), (21190, 4140), (21250, 4048), (21320, 4358), (21335, 3964), (21380, 3864), (21460, 4178)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked224 : Valid part224 := rowList part224 (by decide +kernel)
private def part232 : List (ℕ × ℕ) := [(21515, 4081), (21580, 4233), (21640, 4076), (21710, 4286), (21760, 4295), (21775, 4065), (21880, 3999), (21905, 4185)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked232 : Valid part232 := rowList part232 (by decide +kernel)
private def part240 : List (ℕ × ℕ) := [(21970, 4277), (22030, 3946), (22100, 4716), (22150, 3980), (22160, 4096), (22270, 4246), (22280, 4129), (22360, 4436)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked240 : Valid part240 := rowList part240 (by decide +kernel)
private def part248 : List (ℕ × ℕ) := [(22390, 4062), (22490, 4464), (22525, 4251), (22555, 4312), (22570, 4300), (22640, 4181), (22765, 4215), (22780, 4407)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked248 : Valid part248 := rowList part248 (by decide +kernel)
private def part256 : List (ℕ × ℕ) := [(22900, 4281), (22910, 4299), (22945, 4389), (23035, 4294), (23060, 4276), (23120, 4466), (23140, 4689), (23270, 4478)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked256 : Valid part256 := rowList part256 (by decide +kernel)
private def part264 : List (ℕ × ℕ) := [(23290, 4531), (23335, 4444), (23440, 4385), (23530, 4650), (23545, 4424), (23630, 4508), (23680, 4505), (23725, 4582)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked264 : Valid part264 := rowList part264 (by decide +kernel)
private def part272 : List (ℕ × ℕ) := [(23780, 4533), (23810, 4285), (23855, 4569), (23920, 4602), (24050, 4894), (24070, 4419), (24140, 4725), (24160, 4499)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked272 : Valid part272 := rowList part272 (by decide +kernel)
private def part280 : List (ℕ × ℕ) := [(24245, 4640), (24310, 4609), (24400, 4628), (24440, 4744), (24505, 4850), (24565, 4555), (24650, 4901), (24700, 4648)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked280 : Valid part280 := rowList part280 (by decide +kernel)
private def part288 : List (ℕ × ℕ) := [(24820, 4848), (24830, 4851), (24895, 4757), (24980, 4549), (25090, 4894), (25100, 4587), (25160, 4944), (25220, 5072)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked288 : Valid part288 := rowList part288 (by decide +kernel)
private def part296 : List (ℕ × ℕ) := [(25285, 4803), (25330, 4795), (25415, 4922), (25490, 4526), (25600, 4741), (25610, 5067), (25670, 4895), (25720, 4734)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked296 : Valid part296 := rowList part296 (by decide +kernel)
private def part304 : List (ℕ × ℕ) := [(25840, 4807), (25870, 5015), (25925, 4966), (26000, 5237), (26065, 4941), (26120, 4811), (26240, 4949), (26260, 5213)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked304 : Valid part304 := rowList part304 (by decide +kernel)
private def part312 : List (ℕ × ℕ) := [(26350, 4811), (26380, 4792), (26480, 4883), (26500, 4906), (26585, 5057), (26605, 4985), (26650, 5303), (26690, 5144)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked312 : Valid part312 := rowList part312 (by decide +kernel)
private def part320 : List (ℕ × ℕ) := [(26860, 5111), (26975, 5057), (27010, 5038), (27040, 5470), (27145, 4822), (27200, 5332), (27235, 5079), (27365, 5220)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked320 : Valid part320 := rowList part320 (by decide +kernel)
private def part328 : List (ℕ × ℕ) := [(27400, 5048), (27430, 5260), (27520, 4968), (27560, 5594), (27625, 5487), (27710, 5219), (27760, 5079), (27880, 5515)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked328 : Valid part328 := rowList part328 (by decide +kernel)
private def part336 : List (ℕ × ℕ) := [(27950, 5344), (28015, 5277), (28130, 5236), (28145, 5375), (28220, 5343), (28300, 5107), (28340, 5547), (28390, 5337)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked336 : Valid part336 := rowList part336 (by decide +kernel)
private def part344 : List (ℕ × ℕ) := [(28535, 5396), (28565, 5151), (28645, 5335), (28730, 5881), (28795, 5427), (28900, 5624), (28925, 5429), (28990, 5472)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked344 : Valid part344 := rowList part344 (by decide +kernel)
private def part352 : List (ℕ × ℕ) := [(29000, 5495), (29185, 5483), (29240, 5568), (29290, 5419), (29380, 5830), (29410, 5654), (29510, 5671), (29560, 5339)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked352 : Valid part352 := rowList part352 (by decide +kernel)
private def part360 : List (ℕ × ℕ) := [(29705, 5559), (29770, 5717), (29840, 5383), (29900, 5624), (29965, 5652), (30095, 5629), (30160, 6167), (30220, 5467)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked360 : Valid part360 := rowList part360 (by decide +kernel)
private def part368 : List (ℕ × ℕ) := [(30290, 5917), (30355, 5739), (30430, 5683), (30515, 5604), (30550, 5769), (30680, 6019), (30740, 5822), (30770, 5858)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked368 : Valid part368 := rowList part368 (by decide +kernel)
private def part376 : List (ℕ × ℕ) := [(30880, 5712), (30980, 5544), (31070, 5955), (31120, 5683), (31135, 5839), (31265, 6026), (31330, 6028), (31450, 6129)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked376 : Valid part376 := rowList part376 (by decide +kernel)
private def part384 : List (ℕ × ℕ) := [(31480, 5622), (31610, 5794), (31705, 5904), (31720, 6325), (31870, 5617), (31880, 5823), (31960, 6057), (32045, 6651)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked384 : Valid part384 := rowList part384 (by decide +kernel)
private def part392 : List (ℕ × ℕ) := [(32110, 5839), (32240, 6236), (32360, 5895), (32390, 5830), (32500, 6353), (32600, 5860), (32630, 6257), (32695, 6110)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked392 : Valid part392 := rowList part392 (by decide +kernel)
private def part400 : List (ℕ × ℕ) := [(32770, 6081), (32810, 6211), (32980, 6301), (33020, 6285), (33085, 6225), (33260, 5946), (33280, 6584), (33410, 6369)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked400 : Valid part400 := rowList part400 (by decide +kernel)
private def part408 : List (ℕ × ℕ) := [(33475, 6181), (33490, 6338), (33640, 6279), (33745, 6211), (33800, 6650), (33865, 6347), (34000, 6546), (34060, 6580)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked408 : Valid part408 := rowList part408 (by decide +kernel)
private def part416 : List (ℕ × ℕ) := [(34190, 6515), (34255, 6574), (34280, 6151), (34340, 6518), (34450, 6621), (34520, 6288), (34645, 6536), (34765, 6384)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked416 : Valid part416 := rowList part416 (by decide +kernel)
private def part424 : List (ℕ × ℕ) := [(34775, 6343), (34840, 6674), (34970, 6657), (35020, 6519), (35165, 6570), (35230, 6632), (35320, 6322), (35360, 7405)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked424 : Valid part424 := rowList part424 (by decide +kernel)
private def part432 : List (ℕ × ℕ) := [(35555, 6583), (35600, 6526), (35620, 6963), (35815, 6511), (35920, 6539), (35960, 6436), (36040, 7057), (36140, 6883)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked432 : Valid part432 := rowList part432 (by decide +kernel)
private def part440 : List (ℕ × ℕ) := [(36205, 6760), (36335, 6589), (36490, 6592), (36500, 6567), (36530, 6994), (36725, 6814), (36790, 6943), (36880, 6667)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked440 : Valid part440 := rowList part440 (by decide +kernel)
private def part448 : List (ℕ × ℕ) := [(36920, 7166), (37060, 7114), (37115, 6906), (37120, 6887), (37360, 6746), (37370, 6737), (37505, 6975), (37570, 7661)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked448 : Valid part448 := rowList part448 (by decide +kernel)
private def part456 : List (ℕ × ℕ) := [(37700, 7538), (37760, 6769), (37825, 6922), (37960, 7525), (38090, 7180), (38155, 7066), (38240, 6843), (38420, 7290)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked456 : Valid part456 := rowList part456 (by decide +kernel)
private def part464 : List (ℕ × ℕ) := [(38480, 7719), (38545, 7033), (38590, 7081), (38740, 7541), (38860, 7044), (38930, 7211), (39040, 7078), (39185, 7091)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked464 : Valid part464 := rowList part464 (by decide +kernel)
private def part472 : List (ℕ × ℕ) := [(39220, 7254), (39260, 7492), (39440, 7737), (39520, 7335), (39650, 7646), (39730, 7255), (39800, 7060), (39910, 7577)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked472 : Valid part472 := rowList part472 (by decide +kernel)
private def part480 : List (ℕ × ℕ) := [(40000, 7224), (40105, 7408), (40120, 7517), (40300, 7545), (40430, 7638), (40580, 7142), (40630, 7496), (40690, 7690)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked480 : Valid part480 := rowList part480 (by decide +kernel)
private def part488 : List (ℕ × ℕ) := [(40820, 7827), (40885, 8345), (41080, 7909), (41210, 7789), (41225, 7547), (41275, 7531), (41480, 8101), (41600, 8100)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked488 : Valid part488 := rowList part488 (by decide +kernel)
private def part496 : List (ℕ × ℕ) := [(41665, 7615), (41795, 7545), (41840, 7447), (41990, 8079), (42055, 7768), (42250, 7931), (42340, 7773), (42380, 8050)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked496 : Valid part496 := rowList part496 (by decide +kernel)
private def part504 : List (ℕ × ℕ) := [(42500, 7938), (42640, 8418), (42755, 7651), (42835, 7844), (42920, 8090), (42965, 7810), (43030, 7999), (43160, 8238)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked504 : Valid part504 := rowList part504 (by decide +kernel)
private def part512 : List (ℕ × ℕ) := [(43355, 7836), (43420, 8298), (43520, 8266), (43690, 8034), (43745, 7979), (43810, 8287), (43940, 8338), (44120, 7881)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked512 : Valid part512 := rowList part512 (by decide +kernel)
private def part520 : List (ℕ × ℕ) := [(44200, 9082), (44395, 8173), (44525, 8153), (44540, 8269), (44690, 7943), (44720, 8489), (44915, 8181), (44980, 8719)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked520 : Valid part520 := rowList part520 (by decide +kernel)
private def part528 : List (ℕ × ℕ) := [(45110, 8454), (45305, 9062), (45370, 8570), (45460, 7872), (45560, 8432), (45695, 8106), (45820, 8233), (45890, 8597)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked528 : Valid part528 := rowList part528 (by decide +kernel)
private def part536 : List (ℕ × ℕ) := [(46070, 8474), (46150, 8607), (46240, 8673), (46280, 8954), (46400, 8495), (46580, 8726), (46670, 8716), (46735, 8515)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked536 : Valid part536 := rowList part536 (by decide +kernel)
private def part544 : List (ℕ × ℕ) := [(46960, 8291), (47060, 8982), (47125, 8815), (47360, 8595), (47450, 8980), (47515, 9039), (47645, 8700), (47710, 8968)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked544 : Valid part544 := rowList part544 (by decide +kernel)
private def part552 : List (ℕ × ℕ) := [(47840, 8815), (47980, 8341), (48100, 9394), (48110, 8730), (48280, 9010), (48490, 9117), (48620, 8853), (48740, 8535)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked552 : Valid part552 := rowList part552 (by decide +kernel)
private def part560 : List (ℕ × ℕ) := [(48880, 9168), (49010, 9478), (49130, 8973), (49270, 9195), (49300, 9497), (49465, 8973), (49520, 8661), (49660, 9380)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked560 : Valid part560 := rowList part560 (by decide +kernel)
private def part568 : List (ℕ × ℕ) := [(49790, 9323), (49810, 9136), (49985, 9116), (50180, 9487), (50320, 9629), (50440, 9736), (50570, 9496), (50660, 9442)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked568 : Valid part568 := rowList part568 (by decide +kernel)
private def part576 : List (ℕ × ℕ) := [(50830, 9652), (50915, 9020), (51025, 9360), (51220, 9727), (51340, 9520), (51350, 9385), (51545, 9421), (51610, 9594)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked576 : Valid part576 := rowList part576 (by decide +kernel)
private def part584 : List (ℕ × ℕ) := [(51850, 9722), (51935, 9753), (52000, 10006), (52130, 9627), (52190, 9471), (52480, 9357), (52520, 10035), (52715, 9582)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked584 : Valid part584 := rowList part584 (by decide +kernel)
private def part592 : List (ℕ × ℕ) := [(52870, 9527), (52975, 9513), (53125, 9389), (53170, 9966), (53300, 10230), (53380, 9949), (53560, 10013), (53720, 9776)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked592 : Valid part592 := rowList part592 (by decide +kernel)
private def part600 : List (ℕ × ℕ) := [(53890, 9842), (54020, 9751), (54080, 10366), (54275, 9740), (54400, 10173), (54665, 10278), (54730, 10195), (54860, 10171)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked600 : Valid part600 := rowList part600 (by decide +kernel)
private def part608 : List (ℕ × ℕ) := [(54925, 9828), (55120, 10715), (55250, 10735), (55420, 10072), (55445, 9907), (55640, 10451), (55760, 10537), (55900, 10293)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked608 : Valid part608 := rowList part608 (by decide +kernel)
private def part616 : List (ℕ × ℕ) := [(56030, 10379), (56185, 9949), (56290, 10504), (56440, 10310), (56680, 10699), (56780, 10230), (56960, 10118), (57070, 10497)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked616 : Valid part616 := rowList part616 (by decide +kernel)
private def part624 : List (ℕ × ℕ) := [(57205, 10038), (57290, 10313), (57460, 11399), (57590, 10588), (57655, 10319), (57980, 10668), (58000, 10518), (58175, 10422)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked624 : Valid part624 := rowList part624 (by decide +kernel)
private def part632 : List (ℕ × ℕ) := [(58370, 10698), (58480, 10633), (58565, 11432), (58760, 11219), (58990, 10503), (59020, 10956), (59245, 10613), (59410, 10872)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked632 : Valid part632 := rowList part632 (by decide +kernel)
private def part640 : List (ℕ × ℕ) := [(59450, 10684), (59540, 11165), (59735, 10726), (59800, 10727), (59930, 10970), (60190, 11063), (60320, 11756), (60520, 11243)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked640 : Valid part640 := rowList part640 (by decide +kernel)
private def part648 : List (ℕ × ℕ) := [(60580, 11353), (60710, 11174), (60860, 11003), (61100, 11191), (61295, 10708), (61360, 11460), (61540, 11259), (61685, 11273)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked648 : Valid part648 := rowList part648 (by decide +kernel)
private def part656 : List (ℕ × ℕ) := [(61760, 10904), (62050, 11219), (62140, 11514), (62270, 11340), (62390, 11090), (62530, 11778), (62660, 11689), (62900, 11824)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked656 : Valid part656 := rowList part656 (by decide +kernel)
private def part664 : List (ℕ × ℕ) := [(63050, 11683), (63220, 11125), (63310, 11520), (63440, 12079), (63760, 11092)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem checked664 : Valid part664 := rowList part664 (by decide +kernel)

private def allRows := ((((((part0 ++ part8) ++ (part16 ++ (part24 ++ part32))) ++ ((part40 ++ part48) ++ (part56 ++ (part64 ++ part72)))) ++ (((part80 ++ part88) ++ (part96 ++ (part104 ++ part112))) ++ ((part120 ++ (part128 ++ part136)) ++ (part144 ++ (part152 ++ part160))))) ++ ((((part168 ++ part176) ++ (part184 ++ (part192 ++ part200))) ++ ((part208 ++ part216) ++ (part224 ++ (part232 ++ part240)))) ++ (((part248 ++ part256) ++ (part264 ++ (part272 ++ part280))) ++ ((part288 ++ (part296 ++ part304)) ++ (part312 ++ (part320 ++ part328)))))) ++ (((((part336 ++ part344) ++ (part352 ++ (part360 ++ part368))) ++ ((part376 ++ part384) ++ (part392 ++ (part400 ++ part408)))) ++ (((part416 ++ part424) ++ (part432 ++ (part440 ++ part448))) ++ ((part456 ++ (part464 ++ part472)) ++ (part480 ++ (part488 ++ part496))))) ++ ((((part504 ++ part512) ++ (part520 ++ (part528 ++ part536))) ++ ((part544 ++ part552) ++ (part560 ++ (part568 ++ part576)))) ++ (((part584 ++ part592) ++ (part600 ++ (part608 ++ part616))) ++ ((part624 ++ (part632 ++ part640)) ++ (part648 ++ (part656 ++ part664)))))))
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem distinct_rows : (allRows.map Prod.fst).Nodup := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem enough_gain : enough allRows = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem confirmed : Valid allRows := (join _ _
    (join _ _
    (join _ _
    (join _ _
    (join _ _
    (join _ _
    checked0
    checked8)
    (join _ _
    checked16
    (join _ _
    checked24
    checked32)))
    (join _ _
    (join _ _
    checked40
    checked48)
    (join _ _
    checked56
    (join _ _
    checked64
    checked72))))
    (join _ _
    (join _ _
    (join _ _
    checked80
    checked88)
    (join _ _
    checked96
    (join _ _
    checked104
    checked112)))
    (join _ _
    (join _ _
    checked120
    (join _ _
    checked128
    checked136))
    (join _ _
    checked144
    (join _ _
    checked152
    checked160)))))
    (join _ _
    (join _ _
    (join _ _
    (join _ _
    checked168
    checked176)
    (join _ _
    checked184
    (join _ _
    checked192
    checked200)))
    (join _ _
    (join _ _
    checked208
    checked216)
    (join _ _
    checked224
    (join _ _
    checked232
    checked240))))
    (join _ _
    (join _ _
    (join _ _
    checked248
    checked256)
    (join _ _
    checked264
    (join _ _
    checked272
    checked280)))
    (join _ _
    (join _ _
    checked288
    (join _ _
    checked296
    checked304))
    (join _ _
    checked312
    (join _ _
    checked320
    checked328))))))
    (join _ _
    (join _ _
    (join _ _
    (join _ _
    (join _ _
    checked336
    checked344)
    (join _ _
    checked352
    (join _ _
    checked360
    checked368)))
    (join _ _
    (join _ _
    checked376
    checked384)
    (join _ _
    checked392
    (join _ _
    checked400
    checked408))))
    (join _ _
    (join _ _
    (join _ _
    checked416
    checked424)
    (join _ _
    checked432
    (join _ _
    checked440
    checked448)))
    (join _ _
    (join _ _
    checked456
    (join _ _
    checked464
    checked472))
    (join _ _
    checked480
    (join _ _
    checked488
    checked496)))))
    (join _ _
    (join _ _
    (join _ _
    (join _ _
    checked504
    checked512)
    (join _ _
    checked520
    (join _ _
    checked528
    checked536)))
    (join _ _
    (join _ _
    checked544
    checked552)
    (join _ _
    checked560
    (join _ _
    checked568
    checked576))))
    (join _ _
    (join _ _
    (join _ _
    checked584
    checked592)
    (join _ _
    checked600
    (join _ _
    checked608
    checked616)))
    (join _ _
    (join _ _
    checked624
    (join _ _
    checked632
    checked640))
    (join _ _
    checked648
    (join _ _
    checked656
    checked664)))))))

/-- For even orders between 12822 and 63812. A legal exchange in row zero introduces at
least four distinct lengths absent from the original half-turn board. -/
theorem long_row_exchange {n : ℕ} (lo : 12822 ≤ n) (hi : n ≤ 63813) (he : Even n)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card :=
  allBoards allRows confirmed distinct_rows enough_gain lo hi he p turn

end RookSweep
end

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro n he lo hi p hp
  have lower : 12822 ≤ n := by obtain ⟨j,hj⟩ := he; omega
  exact RookSweep.long_row_exchange lower hi he p hp
