import Stage
namespace OMA.S_oeis_a055176

def sources (v : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => sources v k ++ (labels k).filter (fun u => c k u == v)

lemma labels_iff {u k : ℕ} : u ∈ labels k ↔ 0 < c k u := by simp [labels,c]
lemma labels_nd (k : ℕ) : (labels k).Nodup := by simp [labels,ndDups]

lemma source_iff {u k v : ℕ} :
    u ∈ sources v k ↔ ∃ j, j < k ∧ 0 < c j u ∧ c j u = v := by
  induction k with
  | zero => simp [sources]
  | succ k ih =>
    rw [sources, List.mem_append, ih, List.mem_filter, labels_iff, beq_iff_eq]
    constructor
    · rintro (⟨j,hj,hp,he⟩|⟨hp,he⟩)
      · exact ⟨j,by omega,hp,he⟩
      · exact ⟨k,by omega,hp,he⟩
    · rintro ⟨j,hj,hp,he⟩
      by_cases e : j = k
      · subst j; exact .inr ⟨hp,he⟩
      · exact .inl ⟨j,by omega,hp,he⟩

lemma source_gone {k v u : ℕ} (h : u ∈ sources v k) : v < c k u := by
  obtain ⟨j,hj,hp,he⟩ := source_iff.mp h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
  have := grow hp d
  omega

lemma sources_nd (v k : ℕ) : (sources v k).Nodup := by
  induction k with
  | zero => simp [sources]
  | succ k ih =>
    rw [sources,List.nodup_append]
    refine ⟨ih, (labels_nd _).filter _, ?_⟩
    intro a ha b hb eq
    subst b
    have he := beq_iff_eq.mp (List.mem_filter.mp hb).2
    have := source_gone ha
    omega

lemma sources_step (v k : ℕ) : (sources v (k+1)).length = (sources v k).length + hits k v := by
  have aux (l : List ℕ) : (l.filter (fun u => c k u == v)).length =
      (l.map (c k)).count v := by
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases e : c k a = v <;> simp [e, ih]
  rw [sources, List.length_append, aux]
  rfl

lemma birth_account {v k : ℕ} (h : c k v = 0) (d : ℕ) :
    c (k+1+d) v ≤ d + (sources v (k+1+d)).length := by
  induction d with
  | zero =>
    rw [Nat.add_zero,increment,h,sources_step]
    simp
  | succ d ih =>
    rw [← Nat.add_assoc (k+1), increment,sources_step]
    split <;> omega

theorem sync {t d u v y : ℕ} (miss : ∀ i, d+2 ∉ stage i)
    (pos : 0 < y) (fresh : c t y = 0) (hu : c t u = y) 
    (low : ∀ w, w ≠ u → w ≠ v → c (t+1+d) w < y) :
    c (t+1+d) v = y := by
  have hborn : 0 < c (t+1) y := by
    have := (hit_iff (k := t) (v := y)).mpr ⟨u, by omega, hu⟩
    rw [increment]; omega
  have bound : (sources y (t+1+d)).length ≤ 2 := by
    suffices sources y (t+1+d) ⊆ [u,v] from
      (sources_nd _ _).length_le_of_subset this
    intro w hw
    have := source_gone hw
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_contra h
    push Not at h
    exact Nat.lt_asymm this (low w h.1 h.2)
  have h := birth_account fresh d
  have lo := grow hborn d
  have ne (i : ℕ) : c i y ≠ d+2 := fun eq => miss _ (occurs (by omega) eq)
  have now := ne (t+1+d)
  have later := ne (t+1+d+1)
  rw [increment] at later
  have he : 0 < hits (t+1+d) y := by split at later <;> omega
  obtain ⟨w,_,hw⟩ := hit_iff.mp he
  have wu : w ≠ u := by
    intro eq
    subst w
    have hg := grow (show 0 < c t u by omega) (1+d)
    rw [← Nat.add_assoc t 1 d] at hg
    omega
  by_cases h : w = v
  · exact h ▸ hw
  · have := low w wu h; omega

#print axioms sync
end OMA.S_oeis_a055176
