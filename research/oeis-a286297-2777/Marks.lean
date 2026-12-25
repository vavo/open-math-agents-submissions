import Common
namespace OMA.GreedyQueens
open OMA.S_oeis_a286297
noncomputable section

def idx (r p : ℤ) := r.toNat*r.toNat + (r+p).toNat
def mark (k : ℕ) (r p : ℤ) := -r ≤ p ∧ p ≤ r ∧ a (idx r p) = k

lemma at_idx {r p : ℤ} (h : -r ≤ p) (e : p ≤ r) :
    cell (idx r p) = (r.toNat,p) := by
  rw [idx, cell_flat (by omega)]
  congr 1
  omega

lemma earlier {r p t q : ℤ} (h : -r ≤ p) (e : p ≤ r)
    (u : -t ≤ q) (v : q ≤ t) (b : t < r ∨ t = r ∧ q < p) :
    idx t q < idx r p := by
  rcases b with b|⟨rfl,b⟩
  · exact flat_lt_of_row (by omega) (by omega)
  · unfold idx
    omega

lemma prior {r p : ℤ} {k : ℕ} (h : -r ≤ p) (e : p ≤ r) (g : k < a (idx r p)) :
    ∃ t q : ℤ, mark k t q ∧ (t < r ∨ t = r ∧ q < p) ∧
      (t = r ∨ q = p ∨ t-q = r-p ∨ t+q = r+p) := by
  obtain ⟨j,hj,hk,hc⟩ := previous_blocks g
  obtain ⟨t,u,ht,rfl⟩ := unflat j
  have hb := flat_before (r:=r.toNat) (s:=(r+p).toNat) (by omega) ht hj
  rw [at_idx h e, cell_flat ht] at hc
  change r.toNat = t ∨ p = (u:ℤ)-t ∨ p-r.toNat = (u:ℤ)-t-t ∨ p+r.toNat = (u:ℤ)-t+t at hc
  refine ⟨t,(u:ℤ)-t,⟨by omega,by omega,?_⟩,by omega,by omega⟩
  rw [idx,Int.toNat_natCast,show ((t:ℤ)+((u:ℤ)-t)).toNat = u by omega]
  exact hk

lemma unique {r p t q : ℤ} {k : ℕ} (m : mark k r p) (n : mark k t q)
    (b : t < r ∨ t = r ∧ q < p) :
    t ≠ r ∧ q ≠ p ∧ t-q ≠ r-p ∧ t+q ≠ r+p := by
  obtain ⟨h,e,hk⟩ := m
  obtain ⟨u,v,ht⟩ := n
  have hj := earlier h e u v b
  have hn := greedy_allowed _ (cell (idx t q),a (idx t q))
    ((fill_entries _ _).mpr ⟨_,hj,rfl⟩)
  simp only [at_idx h e,at_idx u v,Conflict,hk,ht] at hn
  omega

end
end OMA.GreedyQueens
