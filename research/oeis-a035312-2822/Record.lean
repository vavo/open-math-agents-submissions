import Growth
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ}

theorem record (h : IsZorach T) (B : ℕ) :
    ∃ v ≥ B, ∀ u ≤ v, score T v * u^3 ≤ score T u * v^3 := by
  have best : ∀ n : ℕ, 0 < n → ∃ v, 0 < v ∧ v ≤ n ∧
      ∀ u ≤ n, score T v * u^3 ≤ score T u * v^3 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro _
      by_cases e : n = 0
      · subst n
        refine ⟨1,by decide,by decide,?_⟩
        intro u hu
        rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;> simp
      obtain ⟨w,wp,wn,small⟩ := ih (by omega)
      by_cases a : score T w * (n+1)^3 ≤ score T (n+1) * w^3
      · refine ⟨w,wp,by omega,?_⟩
        intro u hu
        rcases Nat.eq_or_lt_of_le hu with rfl|lt
        · exact a
        · exact small u (by omega)
      refine ⟨n+1,by omega,le_rfl,?_⟩
      intro u hu
      rcases Nat.eq_or_lt_of_le hu with rfl|lt
      · exact le_rfl
      apply Nat.le_of_mul_le_mul_right _ (show 0 < w^3 by positivity)
      have p := Nat.mul_le_mul_right (u^3) (le_of_not_ge a)
      have b := Nat.mul_le_mul_right ((n+1)^3) (small u (by omega))
      nlinarith only [p,b]
  let q := 198*B^3
  let n := 2^q
  have big : q < n := Nat.lt_two_pow_self
  obtain ⟨v,vp,vn,small⟩ := best n (by omega)
  refine ⟨v,?_,fun u hu => small u (by omega)⟩
  by_contra! vb
  have r := small n le_rfl
  have sn : score T n ≤ 198*n^2 := by
    have a := growth h (q:=q) (n:=n) le_rfl
    have b := growth h (q:=q) (n:=n-1) (Nat.sub_le n 1)
    unfold score n at *
    omega
  have vs : 1 ≤ score T v := by have := (h v).1.1;unfold score;omega
  have e := Nat.mul_le_mul sn (Nat.pow_le_pow_left vb.le 3)
  have t := Nat.mul_lt_mul_of_pos_right big (show 0 < n^2 by positivity)
  unfold q at t
  nlinarith only [t,e,r,Nat.mul_le_mul_right (n^3) vs]

#print axioms record
end OMA.S_oeis_a035312
