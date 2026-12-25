import Phase

namespace OMA.S_oeis_a338347
open OMA.R_oeis_a338347_R2 Finset
variable {s : ℕ → ℕ} {i m q : ℕ}

/-- A start can contain one or several primes. -/
def starts (s : ℕ → ℕ) (i p : ℕ) : Prop :=
  Nat.Prime p ∧ p ∣ s i ∧ ¬ p ∣ s (i-1)

def inside (s : ℕ → ℕ) (m i : ℕ) : Prop :=
  ∀ p, starts s i p → p ∣ m

def splitStart (s : ℕ → ℕ) (m i : ℕ) : Prop :=
  (∃ p, starts s i p ∧ p ∣ m) ∧ (∃ r, starts s i r ∧ ¬ r ∣ m)

lemma ending (hs : IsValid s) (hi : 0 < i) {p : ℕ} (hp : Nat.Prime p)
    (dv : p ∣ s (i+2)) :
    starts s i p ∨ starts s (i+1) p ∨ starts s (i+2) p := by
  obtain ⟨k,lo,up,fst,_,_,prior,_⟩ := hs.2.2 p hp _ dv
  have e : starts s k p := ⟨hp,fst,prior.resolve_left (by omega)⟩
  rcases (show k = i ∨ k = i+1 ∨ k = i+2 by omega) with a|a|a
  · exact .inl (a ▸ e)
  · exact .inr (.inl (a ▸ e))
  · exact .inr (.inr (a ▸ e))

lemma back (hs : IsLexEarliest s) (hm : 0 < m) (hi : 0 < i)
    (miss : ∀ j < i+3, s j ≠ m) (gt : m < s (i+3))
    (a : inside s m (i+1)) (b : inside s m (i+2)) :
    ∃ p, starts s i p ∧ p ∣ m := by
  by_contra! bad
  apply (show ¬ ∃ j < i+3, s j = m from fun ⟨j,hj,e⟩ => miss j hj e)
  apply greedy hs _ _ (by omega) hm gt
  intro p hp dv
  change p ∣ s (i+2) at dv
  rw [← step_of_valid hs.1 (i+3) (by omega) p hp dv]
  rcases ending hs.1 hi hp dv with t|t|t
  · exact iff_of_false (bad p t) (fresh_run hs.1 hp t.2.1 t.2.2).2.2
  · exact iff_of_true (a p t) (fresh_run hs.1 hp t.2.1 t.2.2).2.1
  · exact iff_of_true (b p t) (fresh_run hs.1 hp t.2.1 t.2.2).1

/-- Between a start outside m and two consecutive starts inside m,
the last start outside m has to be mixed. -/
theorem bridge (hs : IsLexEarliest s) (hm : 0 < m) {l u : ℕ}
    (lo : 0 < l) (le : l ≤ u) (first : ¬ inside s m l)
    (miss : ∀ j < u+3, s j ≠ m) (large : ∀ j, l ≤ j → j ≤ u → m < s (j+3))
    (a : inside s m (u+1)) (b : inside s m (u+2)) :
    ∃ i, l ≤ i ∧ i ≤ u ∧ splitStart s m i ∧
      (∀ j, i < j → j ≤ u+2 → inside s m j) := by
  classical
  let J := (Icc l u).filter fun j => ¬ inside s m j
  have ne : J.Nonempty := ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,le⟩,first⟩⟩
  let i := J.max' ne
  obtain ⟨mem,notin⟩ := mem_filter.mp (show i ∈ J from max'_mem J ne)
  obtain ⟨li,iu⟩ := mem_Icc.mp mem
  have after (j : ℕ) (lt : i < j) (up : j ≤ u+2) : inside s m j := by
    rcases (show j ≤ u ∨ j = u+1 ∨ j = u+2 by omega) with h|h|h
    · by_contra no
      exact lt.not_ge (le_max' J j (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,no⟩))
    · exact h.symm ▸ a
    · exact h.symm ▸ b
  refine ⟨i,li,iu,⟨?_,?_⟩,after⟩
  · exact back hs hm (by omega) (fun j hj => miss j (by omega)) (large i li iu)
      (after _ (by omega) (by omega)) (after _ (by omega) (by omega))
  · unfold inside at notin
    push Not at notin
    exact notin

lemma before_even (hs : IsValid s) (hq : Nat.Prime q) (even : 2 ∣ m)
    (fresh : ∀ j < i+3, ¬ q ∣ s j) (hit : s (i+3) = 2*q) :
    inside s m (i+1) ∧ inside s m (i+2) := by
  have aux (p : ℕ) (hp : Nat.Prime p) (prior : ¬ q = p) (dv : p ∣ s (i+3)) : p ∣ m := by
    rw [hit,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq,or_iff_left (Ne.symm prior),
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at dv
    exact dv.symm ▸ even
  constructor
  · rintro p ⟨hp,d,e⟩
    exact aux p hp (fun eq => fresh (i+1) (by omega) (eq.symm ▸ d)) (fresh_run hs hp d e).2.1
  · rintro p ⟨hp,d,e⟩
    exact aux p hp (fun eq => fresh (i+2) (by omega) (eq.symm ▸ d)) (fresh_run hs hp d e).1

#print axioms bridge
#print axioms before_even

/-- At the first three positions involving a fresh prime, no two
distinct primes can start together. -/
lemma first_three (hs : IsLexEarliest s) (hi : 0 < i)
    {p : ℕ} (hp : p.Prime) (big : 3 < p) (pi : p ∣ s i) (prior : ∀ a < i, ¬ p ∣ s a)
    {j : ℕ} (lo : i ≤ j) (up : j ≤ i+2) : ¬ splitStart s m j := by
  rintro ⟨⟨a,⟨ha,da,na⟩,am⟩,⟨b,⟨hb,db,nb⟩,bm⟩⟩
  have ne : a ≠ b := fun h => bm (h ▸ am)
  by_cases eq : j = i
  · subst j
    exact ne ((debut_only hs hi hp pi prior ha da na).symm.trans (debut_only hs hi hp pi prior hb db nb))
  have aux {r : ℕ} (hr : r.Prime) (d : r ∣ s j) (n : ¬ r ∣ s (j-1)) :
      r ∣ s (i+2) ∧ p ≠ r := by
    obtain ⟨mid,_,_⟩ := fresh_run hs.1 hp pi (prior _ (by omega))
    rcases (show j=i+1 ∨ j=i+2 by omega) with h|h
    · subst j
      exact ⟨(fresh_run hs.1 hr d n).1,fun e => n (e ▸ pi)⟩
    · subst j
      exact ⟨d,fun e => n (e ▸ mid)⟩
  obtain ⟨ea,pa⟩ := aux ha da na
  obtain ⟨eb,pb⟩ := aux hb db nb
  rcases last_prime hs hi hp big pi prior ha ea pa with h|⟨h,_,h'⟩ <;>
    rcases last_prime hs hi hp big pi prior hb eb pb with g|⟨g,_,g'⟩
  · exact ne (h.trans g.symm)
  · exact g' (h ▸ ea)
  · exact h' (g ▸ eb)
  · exact ne (h.trans g.symm)

theorem six (hs : IsLexEarliest s) (hm : 0 < m) (even : 2 ∣ m) (hi : 0 < i)
    {p : ℕ} (hp : p.Prime) (big : 3 < p) (pi : p ∣ s i) (prior : ∀ a < i, ¬ p ∣ s a)
    (small : m < p) (hq : q.Prime) (fresh : ∀ j < i+6, ¬ q ∣ s j)
    (hit : s (i+6) = 2*q) (large : ∀ j, i+3 ≤ j → j ≤ i+6 → m < s j)
    (miss : ∀ j < i+6, s j ≠ m) : splitStart s m (i+3) := by
  have out : ¬ inside s m i := by
    intro h
    exact small.not_ge (Nat.le_of_dvd hm (h p ⟨hp,pi,prior _ (by omega)⟩))
  obtain ⟨a,b⟩ := before_even hs.1 (i := i+3) hq even fresh hit
  obtain ⟨j,lo,up,mix,_⟩ := bridge hs hm hi (by omega : i ≤ i+3) out miss
    (fun j lo up => large _ (by omega) (by omega)) a b
  by_cases h : j ≤ i+2
  · exact (first_three hs hi hp big pi prior lo h mix).elim
  · exact (show j = i+3 by omega) ▸ mix

#print axioms first_three
#print axioms six
end OMA.S_oeis_a338347
