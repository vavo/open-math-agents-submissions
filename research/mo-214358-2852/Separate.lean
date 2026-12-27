import Order

namespace OMA.S_mo_214358
variable {n : ℕ} {op : ℕ → ℕ → ℕ} (h : IsBadLaver n op)
include h

theorem increasing {x : ℕ} (hx : 1 ≤ x) (xn : x < n)
    (j : ℕ) (jn : j ≤ n) (f : fresh n op x j) :
    ∀ i, 1 ≤ i → i < j → op x i < op x j := by
  induction j with
  | zero => intro i hi ij; omega
  | succ j ih =>
    intro i hi ij
    have lo := (above h x hx xn j (by omega) (by omega)).1
    have top := f j (by omega) (by omega)
    have step : op x j < op x (j+1) := by
      rw [next h hx xn (by omega) (by omega)]
      exact (above h _ (by omega) top (x+1) (by omega) (by omega)).1
    by_cases eq : i = j
    · rwa [eq]
    exact lt_trans (ih (by omega) (fun k hk kj => f k hk (by omega)) i hi (by omega)) step

theorem no_skip {x u v : ℕ} (hx : 1 ≤ x) (xn : x < n) (uv : u < v)
    (a : visits op n x u) (b : visits op n x v) : op u (x+1) ≤ v := by
  obtain ⟨a,ha,an,e⟩ := a
  obtain ⟨b,hb,bn,g⟩ := b
  obtain ⟨i,⟨li,ri⟩,ei,fi⟩ := first_rank h hx xn ⟨ha,an⟩
  obtain ⟨j,⟨lj,rj⟩,ej,fj⟩ := first_rank h hx xn ⟨hb,bn⟩
  rw [e] at ei
  rw [g] at ej
  have ij : i < j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact lt
    · rw [eq] at ei; omega
    · have bad := increasing h hx xn i ri fi j lj gt
      omega
  rw [← ei, ← next h hx xn li (by omega), ← ej]
  by_cases tight : i+1 = j
  · rw [tight]
  exact (increasing h hx xn j rj fj (i+1) (by omega) (by omega)).le

theorem cannot_follow {x u v : ℕ} (hx : 1 ≤ x) (xn : x+1 < n)
    (pos : 1 ≤ u) (uv : u < v) (vn : v < n)
    (edge : op u (x+1) = v)
    (seen : visits op n (x+1) u) : ¬ visits op n (x+1) v := by
  intro both
  have le := no_skip h (by omega) xn uv seen both
  rw [next h pos (by omega) (by omega) xn,edge] at le
  exact (Nat.not_le_of_gt (above h v (by omega) vn (u+1) (by omega) (by omega)).1) le

#print axioms cannot_follow
end OMA.S_mo_214358
