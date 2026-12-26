import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup

namespace OMA.S_oeis_a055176

/-- The next segment: each integer written so far, in order of first occurrence, followed by the
number of times it has been written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [x, xs.count x])

/-- The first term followed by the first n segments. -/
def stage : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => stage n ++ nextSegment (stage n)

lemma ndDups (l : List ℕ) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, ndDups _⟩
termination_by l.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ xs)

def c (k v : ℕ) := (stage k).count v
def labels (k : ℕ) := (stage k).eraseDups
def hits (k v : ℕ) := ((labels k).map (c k)).count v

lemma increment (k v : ℕ) :
    c (k+1) v = c k v + (if c k v = 0 then 0 else 1) + hits k v := by
  have aux (L : List ℕ) :
      (L.flatMap fun u => [u, c k u]).count v = L.count v + (L.map (c k)).count v := by
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.count_append, ih, List.map_cons]
      simp only [List.count_cons, List.count_nil]
      omega
  have h : (labels k).count v = if c k v = 0 then 0 else 1 := by
    have nd : (labels k).Nodup := by simp [labels,ndDups]
    have hv : v ∈ labels k ↔ 0 < c k v := by simp [labels,c]
    split
    · exact List.count_eq_zero_of_not_mem (fun hm => by have := hv.mp hm; omega)
    · exact List.count_eq_one_of_mem nd (hv.mpr (by omega))
  change (stage (k+1)).count v = _
  rw [stage, List.count_append]
  change c k v + ((labels k).flatMap fun u => [u, c k u]).count v = _
  rw [aux, h, ← Nat.add_assoc]
  rfl

lemma occurs {k v m : ℕ} (hm : 0 < m) (h : c k v = m) : m ∈ stage (k+1) := by
  have hv : v ∈ labels k := by
    have hp : 0 < (stage k).count v := by change 0 < c k v; omega
    simpa [labels] using List.count_pos_iff.mp hp
  rw [stage]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, hv, by simp [← show c k v = (stage k).count v from rfl, h]⟩

lemma grow {v k : ℕ} (h : 0 < c k v) (d : ℕ) : c k v + d ≤ c (k+d) v := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc k, increment]
    split <;> omega

lemma window {m : ℕ} (hm : 1 ≤ m) (miss : ∀ k, m ∉ stage k)
    {k v : ℕ} (h : c k v = 1) :
    ∃ d, d+2 ≤ m ∧ 0 < hits (k+d) v := by
  by_contra he
  have step (d : ℕ) (hd : d < m) : c (k+d) v = 1+d := by
    induction d with
    | zero => exact h
    | succ d ih =>
      have no : hits (k+d) v = 0 := by
        by_contra hx
        exact he ⟨d, by omega, by omega⟩
      rw [← Nat.add_assoc, increment, ih (by omega), no]
      split <;> omega
  have hx := step (m-1) (by omega)
  exact miss _ (occurs hm (v := v) (k := k+(m-1)) (by omega))
lemma hit_iff {k v : ℕ} : 0 < hits k v ↔ ∃ u, 0 < c k u ∧ c k u = v := by
  simp [hits, labels, c]

lemma solitary {k u v : ℕ} (hu : 0 < c k u) (he : c k u = v)
    (uniq : ∀ w, c k w = v → w = u) : hits k v = 1 := by
  have helper (l : List ℕ) : (l.map (c k)).count v = l.count u := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have iff : c k a = v ↔ a = u := ⟨uniq a, fun eq => eq.symm ▸ he⟩
      simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, iff]
  rw [hits, helper]
  apply List.count_eq_one_of_mem (by simp [labels,ndDups])
  simpa [labels,c] using hu

lemma follower {m : ℕ} (hm : 1 ≤ m) (miss : ∀ k, m ∉ stage k)
    {k u v : ℕ} (hu : 0 < c k u) (he : c k u = v)
    (new : c k v = 0) :
    ∃ w d, w ≠ u ∧ d < m ∧ c (k+d) w = v := by
  by_cases h : ∀ w, c k w = v → w = u
  · have hc : c (k+1) v = 1 := by rw [increment, new, solitary hu he h]; decide
    obtain ⟨d,hd,hpos⟩ := window hm miss hc
    obtain ⟨w,_,hw⟩ := hit_iff.mp hpos
    rw [Nat.add_assoc] at hw
    exact ⟨w,1+d,fun eq => by subst w; have := grow hu (1+d); omega, by omega, hw⟩
  · by_contra hn
    exact h (fun w hw => by
      by_contra hne
      exact hn ⟨w,0,hne,hm,hw⟩)



#print axioms follower
end OMA.S_oeis_a055176
