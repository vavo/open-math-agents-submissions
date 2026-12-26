import Pairs

namespace OMA.S_oeis_a397740

def visibleCount (buildings : List ℕ) (h : ℕ) : ℕ :=
  ((Finset.range buildings.length).filter fun i =>
    ∀ k ∈ Finset.Ioo i buildings.length,
      (buildings.length - i) * buildings[k]! ≤
        (buildings.length - k) * buildings[i]! + (k - i) * h).card

def nextHeight (buildings : List ℕ) : ℕ :=
  ((List.range (buildings.length + 1)).find?
    fun h => decide (visibleCount buildings h = h)).getD 0

def cityPrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 => let buildings := cityPrefix n
             buildings ++ [nextHeight buildings]

def a (n : ℕ) : ℕ := (cityPrefix n).sum

open Finset Skyline
open scoped Classical

def x (n : ℕ) := nextHeight (cityPrefix n)

@[simp] lemma len (n : ℕ) : (cityPrefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cityPrefix, ih]

lemma entry {i n : ℕ} (h : i < n) : (cityPrefix n)[i]! = x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      simp [cityPrefix, x, getElem!_pos]
    · have u : i < n := by omega
      have l : i < (cityPrefix n).length := by simpa
      rw [cityPrefix, getElem!_pos _ _ (by simp; omega), List.getElem_append_left l,
        ← getElem!_pos (cityPrefix n) i l]
      exact ih u

lemma total (n : ℕ) : a n = ∑ i ∈ range n, x i := by
  unfold a
  induction n with
  | zero => rfl
  | succ n ih => simp [cityPrefix, sum_range_succ, ih, x]

lemma count (n t : ℕ) : visibleCount (cityPrefix n) t =
    ((range n).filter (fun i => Sees x i n t)).card := by
  unfold visibleCount
  simp only [len]
  refine congrArg Finset.card (filter_congr ?_)
  intro i hi
  have lt := mem_range.mp hi
  rw [entry lt]
  constructor
  · intro b
    refine ⟨lt, fun k ik kn => ?_⟩
    simpa only [entry kn] using b k (mem_Ioo.mpr ⟨ik,kn⟩)
  · intro b k hk
    obtain ⟨ik,kn⟩ := mem_Ioo.mp hk
    rw [entry kn]
    exact b.2 _ ik kn

lemma before (p : ℕ → Bool) (n t : ℕ)
    (h : t < ((List.range n).find? p).getD 0) : ¬ p t := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.find?_append] at h
    cases e : (List.range n).find? p with
    | some k =>
      rw [e] at h ih
      exact ih h
    | none =>
      rw [e] at h
      by_cases b : p n
      · simp [b] at h
        exact List.find?_eq_none.mp e t (List.mem_range.mpr h)
      · simp [b] at h

theorem trial (N : ℕ) : Trial x N := by
  intro j _ t h
  rw [← count]
  induction t with
  | zero =>
    have b := before (fun h => decide (visibleCount (cityPrefix j) h = h))
      ((cityPrefix j).length + 1) 0 h
    simp at b
    omega
  | succ t ih =>
    have b := before (fun h => decide (visibleCount (cityPrefix j) h = h))
      ((cityPrefix j).length + 1) (t+1) h
    simp only [decide_eq_true_eq] at b
    have mono : visibleCount (cityPrefix j) t ≤ visibleCount (cityPrefix j) (t+1) := by
      rw [count,count]
      apply card_le_card
      intro i hi
      obtain ⟨u,v,w⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨u,v,fun k ik kj =>
        le_trans (w k ik kj) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ t)) _)⟩
    specialize ih (by omega)
    omega

theorem crowded_prefix {N g m : ℕ} (hg : 0 < g) (hm : g ≤ 2^m) :
    ((range N).filter (fun j => Block x j g)).card * g * g ≤ (m+2)*a N := by
  rw [total]
  apply crowded x hg hm (trial N)
  intro j hj
  exact ⟨mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

#print axioms crowded_prefix
end OMA.S_oeis_a397740
