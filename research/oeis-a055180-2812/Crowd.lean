import Ranks
import Mathlib.Data.Finset.Card
namespace OMA.S_oeis_a055180

def atLeast (x t : ℕ) : Finset ℕ :=
  (stage t).toFinset.filter (fun y => x ≤ (stage t).count y)

def exactly (x t : ℕ) : Finset ℕ :=
  (stage t).toFinset.filter (fun y => x = (stage t).count y)

lemma exact_card (x t : ℕ) : (exactly x t).card = hits x t := by
  let l := (stage t).eraseDups
  have hn : l.Nodup := nodupLoop (stage t) [] (by simp)
  have e : exactly x t = (l.filter (fun y => (stage t).count y == x)).toFinset := by
    ext
    simp only [l, exactly, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
      List.mem_eraseDups, beq_iff_eq]
    grind
  rw [e, List.toFinset_card_of_nodup (hn.filter _)]
  change _ = (l.map (stage t).count).count x
  generalize l = ys
  induction ys with
  | nil => simp
  | cons a ys ih =>
    simp only [List.filter_cons, List.map_cons, List.count_cons]
    split <;> simp_all

lemma atLeast_mono {x t u : ℕ} (h : t ≤ u) : atLeast x t ⊆ atLeast x u := by
  intro y hy
  simp only [atLeast, Finset.mem_filter, List.mem_toFinset, ← List.count_pos_iff] at *
  have : (stage t).count y ≤ (stage u).count y := nondec y h
  omega

lemma grow {x b : ℕ} (s : ℕ) :
    reports x b (s+1) ≤ (atLeast x (b+s)).card := by
  induction s with
  | zero =>
    rw [reports, reports, Nat.zero_add, ← exact_card]
    apply Finset.card_le_card
    intro y hy
    simp [exactly, atLeast] at *
    exact ⟨hy.1, le_of_eq hy.2⟩
  | succ s ih =>
    let t := b+s
    let u := b+(s+1)
    have h : t+1 = u := by unfold t u; omega
    have dis : Disjoint (atLeast x t) (exactly x u) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      simp [atLeast, exactly] at hy hz
      rw [← h, step, if_pos hy.1] at hz
      omega
    have sub : atLeast x t ∪ exactly x u ⊆ atLeast x u := by
      apply Finset.union_subset (atLeast_mono (by omega))
      intro y hy
      simp [exactly, atLeast] at *
      exact ⟨hy.1, le_of_eq hy.2⟩
    have q := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis, exact_card] at q
    rw [reports.eq_2 x b (s+1)]
    exact le_trans (Nat.add_le_add_right ih _) q

lemma crowded {x y b c s u r q m : ℕ} (hxy : x < y)
    (h : reports x b s < r) (h' : r ≤ reports x b (s+1))
    (g : q ≤ reports y c (u+1)) (hs : s+r=m+1) (hu : u+q=m+1)
    (rev : r + c ≤ q + b) :
    q < (atLeast x (b+s)).card := by
  have order : c+u ≤ b+s := by omega
  have bound : q ≤ (atLeast y (b+s)).card :=
    le_trans (le_trans g (grow u)) (Finset.card_le_card (atLeast_mono order))
  have pos : 0 < hits x (b+s) := by
    rw [reports.eq_2 x b s] at h'
    omega
  rw [← exact_card] at pos
  obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
  have strict : atLeast y (b+s) ⊂ atLeast x (b+s) := by
    constructor
    · intro a ha
      simp [atLeast] at ha ⊢
      exact ⟨ha.1, by omega⟩
    · intro sub
      simp [exactly] at hz
      have hm : z ∈ atLeast x (b+s) := by simp [atLeast, hz.1, hz.2]
      have := sub hm
      simp [atLeast] at this
      omega
  exact lt_of_le_of_lt bound (Finset.card_lt_card strict)

theorem three {x y b s u r q m : ℕ} (hxy : x < y)
    (h : reports x b s < r) (h' : r ≤ reports x b (s+1))
    (g : q ≤ reports y (b+1) (u+1)) (hs : s+r=m+1) (hu : u+q=m+1)
    (hr : 2 ≤ r) (few : (atLeast x (b+s)).card ≤ 3) : q ≤ r := by
  by_contra hn
  have := crowded hxy h h' g hs hu (by omega)
  omega
end OMA.S_oeis_a055180
#print axioms OMA.S_oeis_a055180.three
