import Factor
namespace Trial
open OMA.S_oeis_a233592 Sykora
theorem pos {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) :
    0 < (atDigit k i).u ∧ 0 < (atDigit k i).w := by
  induction i with
  | zero => simp [atDigit]; omega
  | succ i ih =>
    let a := atDigit k i
    let t := b k i
    have he : (a.u:ℝ) * r k i ^ 2 = 2*a.v*r k i + a.w := equation hk hs i
    have px : 0 < r k i := lt_of_lt_of_le zero_lt_one (orbit hk hs i).2
    have pu : (0:ℝ) < a.u := by exact_mod_cast ih.1
    have pw : (0:ℝ) < a.w := by exact_mod_cast ih.2
    have pt : (0:ℝ) < t := by exact_mod_cast digit_pos hk hs i
    have hb : 0 < r k i - t :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) ((orbit hk hs i).1.ne_int _).symm)
    have h1 : 0 < (a.u:ℝ)*r k i - 2*a.v := by
      apply pos_of_mul_pos_right _ px.le
      nlinarith
    have h2 : 0 < (a.w:ℝ) + t*(2*(a.v:ℝ)-t*(a.u:ℝ)) := by
      nlinarith only [he,mul_pos hb (add_pos h1 (mul_pos pt pu))]
    change 0 < a.w + t*(2*a.v-t*a.u) ∧ 0 < t^2*a.u
    exact ⟨by exact_mod_cast h2,mul_pos (pow_pos (digit_pos hk hs i) _) ih.1⟩

theorem above {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) :
    let a := atDigit k (i+1)
    let t := b k (i+1)
    (t-1)*a.w < 2*t*a.v := by
  let a := atDigit k (i+1)
  let t := b k (i+1)
  have ht : 0 < t := digit_pos hk hs _
  have h : 0 < a.u+2*a.v-a.w := by
    have e : a.u+2*a.v-a.w = (atDigit k i).w := by
      simp only [a,atDigit,step]; ring
    rw [e]; exact (pos hk hs i).2
  have h' : 0 < a.w+t*(2*a.v-t*a.u) := (pos hk hs (i+2)).1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ t+1 by omega)
  nlinarith only [h',mul_pos (pow_pos ht 2) h]
#print axioms above
end Trial
