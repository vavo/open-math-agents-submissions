import Stream
namespace Entry

def fresh (q k : ℕ) : Prop := (∀ i < k+3, ¬ q ∣ v i) ∧ q ∣ v (k+3)

theorem fresh_exists {q : ℕ} (hq : q.Prime) (big : 3<q) : ∃ k, fresh q k := by
  obtain ⟨i,_,hi⟩ := recurs hq 0
  have h : ∃ j, q ∣ v j := ⟨i,hi⟩
  have hx := Nat.find_spec h
  have lo : 3 ≤ Nat.find h := by
    by_contra! bad
    have bound := Nat.le_of_dvd (positive _) hx
    generalize Nat.find h = a at bad bound
    interval_cases a <;> simp [v] at bound <;> omega
  refine ⟨Nat.find h-3,?_⟩
  unfold fresh
  rw [Nat.sub_add_cancel lo]
  exact ⟨fun i hi => Nat.find_min h hi,hx⟩

theorem birth_cap {q k : ℕ} (hq : q.Prime) (big : 3 < q)
    (freshq : fresh q k) {i} (hi : i < k+3) :
    (∀ r : ℕ, r.Prime → r ∣ v i → r < q) ∧ v i ≤ q*q := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < 3
    · have h : v i ≤ 3 := by interval_cases i <;> simp [v]
      have hq' := Nat.le_mul_of_pos_right q hq.pos
      exact ⟨fun r _ d => lt_of_le_of_lt (Nat.le_of_dvd (positive _) d) (by omega),by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
    obtain ⟨s,hs,sx,sz⟩ := common j
    have ly := ih (j+1) (by omega) (by omega)
    have sq := ly.1 s hs sx
    have h := (greedy j).2 _ (multiple_rule hs sx (adjacent _)
      (hq.coprime_iff_not_dvd.mpr (freshq.1 _ (by omega)))
      (hq.coprime_iff_not_dvd.mpr (freshq.1 _ (by omega))))
      (fun t ht eq => freshq.1 t (by omega) (eq ▸ dvd_mul_right q s))
    refine ⟨?_,h.trans (Nat.mul_le_mul_left _ sq.le)⟩
    intro r hr rd
    by_contra! ge
    have rs : r.Coprime s := hr.coprime_iff_not_dvd.mpr
      (fun d => (Nat.le_of_dvd hs.pos d).not_gt (lt_of_lt_of_le sq ge))
    have l := Nat.le_of_dvd (positive _) (rs.mul_dvd_of_dvd_of_dvd rd sz)
    have eq := Nat.le_of_mul_le_mul_right (l.trans h) hs.pos
    exact freshq.1 _ hi ((le_antisymm ge eq) ▸ rd)

theorem unique_birth {q r k : ℕ} (pr : r.Prime) (fq : fresh q k) (fr : fresh r k)
    (pq : q.Prime) : q = r := by
  obtain ⟨s,hs,sx,h⟩ := first_birth pq fq.1 fq.2
  have d := fr.2
  rw [h] at d
  exact ((Nat.prime_dvd_prime_iff_eq pr pq).mp
    ((pr.dvd_mul.mp d).resolve_right fun ds => fr.1 _ (by omega) (ds.trans sx))).symm

#print axioms birth_cap
end Entry
