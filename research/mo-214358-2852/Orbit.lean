import Visit
import Mathlib.Logic.Function.Iterate

namespace OMA.S_mo_214358
variable {n : ℕ} {op : ℕ → ℕ → ℕ} (h : IsBadLaver n op)
  {u : ℕ} (hu : 1 ≤ u) (un : u < n)

def walk (op : ℕ → ℕ → ℕ) (u : ℕ) (v : ℕ) : ℕ := op v (u+1)
include h hu un

theorem entries (j : ℕ) (hj : 1 ≤ j) (jn : j ≤ n) :
    (walk op u)^[j] n = op u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j = 0
    · subst j
      rw [Function.iterate_one,walk,h.1 _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),one h hu un]
    rw [Function.iterate_succ_apply',ih (by omega) (by omega),next h hu un (by omega) (by omega)]
    rfl

theorem returns (v : ℕ) (hv : 1 ≤ v) (vn : v ≤ n) : ∃ k, (walk op u)^[k] v = n := by
  by_cases e : v = n
  · exact ⟨0,e⟩
  obtain ⟨lo,hi⟩ := above h v hv (by omega) (u+1) (by omega) (by omega)
  obtain ⟨k,ek⟩ := returns (op v (u+1)) (by omega) hi
  exact ⟨k+1,by rw [Function.iterate_succ_apply]; exact ek⟩
termination_by n-v
decreasing_by omega

theorem repeat_gap {a b : ℕ} (ha : 1 ≤ a) (ab : a < b) (bn : b ≤ n)
    (eq : op u a = op u b) : op u (b-a) = n := by
  obtain ⟨lo,hi⟩ := above h u hu un a ha (by omega)
  obtain ⟨k,ek⟩ := returns h hu un (op u a) (by omega) hi
  have step : (walk op u)^[b-a] (op u a) = op u a := by
    rw [← entries h hu un a ha (by omega), ← Function.iterate_add_apply,
        Nat.sub_add_cancel ab.le,entries h hu un b (by omega) bn,← eq,entries h hu un a ha (by omega)]
  rw [← entries h hu un (b-a) (by omega) (by omega)]
  calc
    _ = (walk op u)^[b-a] ((walk op u)^[k] (op u a)) := by rw [ek]
    _ = (walk op u)^[k] ((walk op u)^[b-a] (op u a)) := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    _ = n := by rw [step,ek]

omit hu un in
theorem gate_top (x v : ℕ) (hx : 1 ≤ x) (gap : x+1 < v) (vn : v ≤ n)
    (hit : visits op n x v) :
    ∃ b, x ≤ b ∧ b < v-1 ∧ visits op n b (v-1) ∧ op (v-1) b = n := by
  obtain ⟨b,l,r,vis,e⟩ := gate h x v hx gap vn hit
  exact ⟨b,l,r,vis,repeat_gap h (by omega) (by omega) (by omega) (by omega) (by omega) e.symm⟩

#print axioms gate_top
end OMA.S_mo_214358
