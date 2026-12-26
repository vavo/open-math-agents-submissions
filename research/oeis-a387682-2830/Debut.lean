import Base
open OMA.S_oeis_a387682 OMA.P_oeis_a387682_R1_H2
namespace Debut
variable {x y p q m k : ℕ} {s : List ℕ}

def New (p : ℕ) (s : List ℕ) := ∀ u ∈ s, ¬p ∣ u

lemma old (i : ℕ) (pos : 0 < s.getD i 0) : s.getD i 0 ∈ s := by
  by_cases h : i < s.length
  · simp [List.getD,h]
  · simp [List.getD, List.getElem?_eq_none (by omega : s.length ≤ i)] at pos

lemma strip (hq : q.Prime) (fresh : ¬ q ∣ x) (share : 1 < Nat.gcd (q*k) x) (hm : 0 < m) :
    1 < Nat.gcd (m*k) x := by
  have dv := Nat.gcd_dvd_right (q*k) x
  have gk := (hq.coprime_iff_not_dvd.mpr (mt (fun h => dvd_trans h dv) fresh)).symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (q*k) x)
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro h;apply fresh;rw [h];exact dvd_zero _)
  exact lt_of_lt_of_le share (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hx)
    (Nat.dvd_gcd (gk.mul_left m) dv))

lemma up (h : x < y) (e : s.getD 0 0 = y) (f : s.getD 1 0 = x) (hs : Inv s)
    (hq : q.Prime) (new : New q s) (eq : next s = q*k) :
    ∀ m, 0 < m → m < q → m*k ∈ s := by
  have pos := (next_spec s hs).1
  have kp : 0 < k := by rw [eq] at pos;exact (Nat.pos_of_mul_pos_left pos)
  have ymem := old (s:=s) 0 (by have := hs.2.2.2.1;omega)
  have xmem := old (s:=s) 1 (by have := hs.2.2.2.2;omega)
  rw [e] at ymem
  rw [f] at xmem
  let U := {v : ℕ | 0 < v ∧ v ∉ s ∧ 1 < Nat.gcd v y ∧ 1 < Nat.gcd v x}
  have ne : U.Nonempty := by
    by_contra b
    have un : U = ∅ := Set.not_nonempty_iff_eq_empty.mp b
    unfold OMA.S_oeis_a387682.next at pos
    rw [e,f,if_pos h] at pos
    change 0 < sInf U at pos
    simp [un] at pos
  unfold OMA.S_oeis_a387682.next at eq
  rw [e,f,if_pos h] at eq
  have hit := Nat.sInf_mem ne
  change sInf U = q*k at eq
  rw [eq] at hit
  intro m hm lt
  by_contra miss
  have alt : m*k ∈ U := ⟨Nat.mul_pos hm kp,miss,strip hq (new _ ymem) hit.2.2.1 hm,
    strip hq (new _ xmem) hit.2.2.2 hm⟩
  have := Nat.sInf_le alt
  rw [eq] at this
  exact (Nat.mul_lt_mul_of_pos_right lt kp).not_ge this

lemma down (hs : Inv s) (h : ¬ s.getD 1 0 < s.getD 0 0) (hp : p.Prime)
    (new : New p s) : next s ≤ p := by
  unfold OMA.S_oeis_a387682.next
  rw [if_neg h]
  exact Nat.sInf_le ⟨hp.pos,fun m => new p m (dvd_refl _),
    hp.coprime_iff_not_dvd.mpr (new _ (old 0 (by have := hs.2.2.2.1;omega))),
    hp.coprime_iff_not_dvd.mpr (new _ (old 1 (by have := hs.2.2.2.2;omega)))⟩

theorem order (hs : Inv s) (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (np : New p s) (nq : New q s) : ¬ q ∣ next s := by
  intro dv
  by_cases h : s.getD 1 0 < s.getD 0 0
  · obtain ⟨k,eq⟩ := dv
    exact np _ (up h rfl rfl hs hq nq eq p hp.pos lt) (dvd_mul_right p k)
  exact lt.not_ge ((Nat.le_of_dvd (next_spec _ hs).1 dv).trans (down hs h hp np))
#print axioms order
end Debut
