import Base
import Mathlib.Order.Lattice.Nat
namespace OMA.S_oeis_a055180

lemma nodupLoop (xs ys : List ℕ) (hy : ys.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => simpa [List.eraseDupsBy.loop] using hy
  | cons a l ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ hy
    · apply ih
      simp_all
      grind

def hits (x t : ℕ) : ℕ := ((stage t).eraseDups.map (stage t).count).count x

lemma splitCount (x : ℕ) (xs ys : List ℕ) :
    (ys.flatMap (fun y => [y, xs.count y])).count x =
      ys.count x + (ys.map xs.count).count x := by
  induction ys with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.count_append, List.count_cons, List.map_cons, ih,
      List.count_nil]
    omega

lemma step (x t : ℕ) :
    (stage (t+1)).count x = (stage t).count x +
      (if x ∈ stage t then 1 else 0) + hits x t := by
  rw [stage, List.count_append, nextSegment, splitCount]
  have hn : (stage t).eraseDups.Nodup := nodupLoop (stage t) [] (by simp)
  unfold hits
  by_cases h : x ∈ stage t
  · rw [if_pos h, List.count_eq_one_of_mem hn (List.mem_eraseDups.mpr h)]
    omega
  · rw [if_neg h, List.count_eq_zero_of_not_mem (by simpa using h : x ∉ (stage t).eraseDups)]
    omega

def Fresh (x b : ℕ) : Prop := x ∉ stage b ∧ 0 < hits x b

def reports (x b : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => reports x b s + hits x (b+s)

lemma age {x b : ℕ} (f : Fresh x b) (s : ℕ) :
    0 < reports x b (s+1) ∧ (stage (b+s+1)).count x = s + reports x b (s+1) := by
  induction s with
  | zero =>
    simp [reports, step, f.1, List.count_eq_zero_of_not_mem f.1, f.2]
  | succ s ih =>
    have hx : x ∈ stage (b+s+1) := List.count_pos_iff.mp (by omega)
    rw [reports.eq_2 x b (s+1)]
    rw [← Nat.add_assoc b s 1, step, if_pos hx]
    omega

lemma nondec (x : ℕ) : Monotone (fun t => (stage t).count x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step]
  omega

lemma finiteCross {u : ℕ → ℕ} {m k : ℕ} (lo : u 0 < m) (hi : m < u k)
    (avoid : ∀ i, u i ≠ m) :
    ∃ s < k, u s < m ∧ m < u (s+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : u k < m
    · exact ⟨k, by omega, h, hi⟩
    · obtain ⟨s,hs,g⟩ := ih (by have := avoid k; omega)
      exact ⟨s, by omega, g⟩

def Jump (x b m : ℕ) : Prop :=
  ∃ s r : ℕ, 2 ≤ r ∧ s + r = m+1 ∧ reports x b s < r ∧ r ≤ reports x b (s+1)

theorem rank_iff {x b m : ℕ} (f : Fresh x b) (hm : 0 < m) :
    (∀ t, (stage t).count x ≠ m) ↔ Jump x b m := by
  have hz := List.count_eq_zero_of_not_mem f.1
  have prev (s : ℕ) : (stage (b+s)).count x = (s-1) + reports x b s := by
    cases s with
    | zero => simp [reports, hz]
    | succ s => simpa only [Nat.add_assoc, Nat.add_sub_cancel] using (age f s).2
  constructor
  · intro avoid
    obtain ⟨s, hs, lo, hi⟩ := finiteCross (u := fun i => (stage (b+i)).count x)
      (k := m+1) (m := m) (by simpa [hz]) (by
        rw [← Nat.add_assoc]
        have := age f m
        omega) (fun i => avoid (b+i))
    rw [← Nat.add_assoc] at hi
    have := age f s
    have := prev s
    have hp : s ≠ 0 → 0 < reports x b s := by
      cases s with
      | zero => simp
      | succ k => exact fun _ => (age f k).1
    exact ⟨s, m+1-s, by omega, by omega, by omega, by omega⟩
  · rintro ⟨s,r,hr,he,hl,hu⟩ i
    have := age f s
    have := prev s
    by_cases h : i ≤ b+s
    · have q : (stage i).count x ≤ (stage (b+s)).count x := nondec x h
      by_cases h0 : s = 0
      · subst s
        simp only [Nat.add_zero] at q
        omega
      · omega
    · have q : (stage (b+s+1)).count x ≤ (stage i).count x := nondec x (by omega)
      omega

lemma report_mem {x m : ℕ} (hm : 0 < m) (t : ℕ)
    (e : (stage t).count x = m) : m ∈ stage (t+1) := by
  have hx : x ∈ stage t := List.count_pos_iff.mp (by omega)
  rw [stage]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨x, List.mem_eraseDups.mpr hx, by simp [e]⟩)

theorem pair_cover {x y b c m : ℕ} (fx : Fresh x b) (fy : Fresh y c)
    (hm : 0 < m) (hd : ¬(Jump x b m ∧ Jump y c m)) : ∃ n, m ∈ stage n := by
  by_contra h
  apply hd
  exact ⟨(rank_iff fx hm).mp (fun t e => h ⟨_, report_mem hm t e⟩),
    (rank_iff fy hm).mp (fun t e => h ⟨_, report_mem hm t e⟩)⟩

end OMA.S_oeis_a055180
#print axioms OMA.S_oeis_a055180.pair_cover
