import Lift
namespace Cute

def Ratio (x y : ℕ) := 19*(y+1) ≤ 10*x ∧ 10*(x+1) ≤ 21*y

def Band (n s x y : ℕ) := (x*(3*y+1))*s ≤ n ∧ n ≤ (x+1)*(3*y+2)*s

lemma oneDigit (x y n s : ℕ) (hr : Ratio x y) (h : Band n (49*s) x y) :
    ∃ i j : ℕ, X i ∧ Y j ∧ Band n s (7*x+i) (7*y+j) := by
  unfold Ratio at hr
  have gap (a b c d : ℕ)
      (le : ((7*x+a)+1)*(3*(7*y+b)+2) ≥ (7*x+c)*(3*(7*y+d)+1))
      (hi : ¬ n ≤ ((7*x+a)+1)*(3*(7*y+b)+2)*s) :
      (7*x+c)*(3*(7*y+d)+1)*s ≤ n :=
    le_trans (Nat.mul_le_mul_right s le) (le_of_not_ge hi)
  have low : (7*x+0)*(3*(7*y+2)+1)*s ≤ n := by
    convert h.1 using 1; ring
  by_cases hi : n ≤ ((7*x+0)+1)*(3*(7*y+2)+2)*s
  · exact ⟨0,2,by decide,by decide,low,hi⟩
  have low := gap 0 2 1 2 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+1)+1)*(3*(7*y+2)+2)*s
  · exact ⟨1,2,by decide,by decide,low,hi⟩
  have low := gap 1 2 0 3 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+0)+1)*(3*(7*y+3)+2)*s
  · exact ⟨0,3,by decide,by decide,low,hi⟩
  have low := gap 0 3 1 3 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+1)+1)*(3*(7*y+3)+2)*s
  · exact ⟨1,3,by decide,by decide,low,hi⟩
  have low := gap 1 3 0 4 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+0)+1)*(3*(7*y+4)+2)*s
  · exact ⟨0,4,by decide,by decide,low,hi⟩
  have low := gap 0 4 1 4 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+1)+1)*(3*(7*y+4)+2)*s
  · exact ⟨1,4,by decide,by decide,low,hi⟩
  have low := gap 1 4 5 2 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+5)+1)*(3*(7*y+2)+2)*s
  · exact ⟨5,2,by decide,by decide,low,hi⟩
  have low := gap 5 2 6 2 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+6)+1)*(3*(7*y+2)+2)*s
  · exact ⟨6,2,by decide,by decide,low,hi⟩
  have low := gap 6 2 5 3 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+5)+1)*(3*(7*y+3)+2)*s
  · exact ⟨5,3,by decide,by decide,low,hi⟩
  have low := gap 5 3 6 3 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+6)+1)*(3*(7*y+3)+2)*s
  · exact ⟨6,3,by decide,by decide,low,hi⟩
  have low := gap 6 3 5 4 (by ring_nf; omega) hi
  by_cases hi : n ≤ ((7*x+5)+1)*(3*(7*y+4)+2)*s
  · exact ⟨5,4,by decide,by decide,low,hi⟩
  have low := gap 5 4 6 4 (by ring_nf; omega) hi
  refine ⟨6,4,by decide,by decide,low,?_⟩
  convert h.2 using 1; ring

lemma refineHigh (k n s x y : ℕ) (hr : Ratio x y)
    (hx : Good X x) (hy : Good Y y) (h : Band n (49^k*s) x y) :
    ∃ u v, Good X u ∧ Good Y v ∧ Band n s u v ∧
      7^k*x ≤ u ∧ u+1 ≤ 7^k*(x+1) ∧ 7^k*y ≤ v ∧ v+1 ≤ 7^k*(y+1) := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero,one_mul] at h ⊢
    exact ⟨x,y,hx,hy,h,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    obtain ⟨i,j,hi,hj,hb⟩ := oneDigit x y _ _ hr h
    have h1 := hi
    have h2 := hj
    unfold X at h1
    unfold Y at h2
    have hr' : Ratio (i+7*x) (j+7*y) := by unfold Ratio at *; omega
    rw [add_comm (7*x),add_comm (7*y)] at hb
    obtain ⟨u,v,hu,hv,ht,hu1,hu2,hv1,hv2⟩ := ih _ _ hr'
      (prepend hi (by omega) hx) (prepend hj (by omega) hy) hb
    rw [pow_succ,mul_assoc,mul_assoc,mul_assoc,mul_assoc]
    exact ⟨u,v,hu,hv,ht,(Nat.mul_le_mul_left _ (by omega)).trans hu1,
      hu2.trans (Nat.mul_le_mul_left _ (by omega)),(Nat.mul_le_mul_left _ (by omega)).trans hv1,
      hv2.trans (Nat.mul_le_mul_left _ (by omega))⟩
#print axioms refineHigh
end Cute
