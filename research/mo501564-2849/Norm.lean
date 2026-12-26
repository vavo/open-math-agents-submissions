import Transfer
namespace PellBarrier

theorem narrow {b t x y C : ℤ} (hb : 1 < b) (ht : 0 < t)
    (hx : 0 ≤ x) (hy : 0 < y) (lo : 1-b < C) (hi : C < b)
    (e : x^2-disc b t*y^2=C ∨ x^2-disc (-b) t*y^2=C) :
    ∃ X Y : ℤ, |Y| < y ∧ t ∣ Y+y ∧ (t ∣ X-x ∨ t ∣ X+x) ∧
      (x^2-disc b t*y^2=C → X^2-disc b t*Y^2=C) ∧
      (x^2-disc (-b) t*y^2=C → X^2-disc (-b) t*Y^2=C) := by
  have bp : 0 < b := by omega
  have ht2 : 1 ≤ t^2 := by nlinarith
  have hy2 : 1 ≤ y^2 := by nlinarith
  have by2 := le_mul_of_one_le_right bp.le hy2
  have B := mul_pos (mul_pos bp ht) hy
  have disj : x^2-disc b t*y^2=C → x^2-disc (-b) t*y^2=C → False := by
    unfold disc
    intro h k
    nlinarith only [h,k,by2,bp]
  rcases e with e|e
  · let z := x-b*t*y
    have zp : 0 < z := by
      apply sub_pos.mpr
      by_contra! h
      have h2 := pow_le_pow_left₀ hx h 2
      unfold disc at e
      nlinarith only [h2,e,by2,lo]
    have yz : t*z < y := by
      by_contra! bad
      have h : C = z^2 + b*y*(2*t*z-y) := by unfold disc at e; unfold z; rw [← e]; ring
      have g := le_mul_of_one_le_right (mul_pos bp hy).le (show 1 ≤ 2*t*z-y by linarith only [bad,hy])
      nlinarith only [h,g,hi,sq_nonneg z,le_mul_of_one_le_right bp.le (show 1 ≤ y by omega)]
    let Y := 2*t*z-y
    refine ⟨z+b*t*Y,Y,abs_lt.mpr ⟨?_,?_⟩,⟨2*z,by unfold Y; ring⟩,
      Or.inl ⟨b*(Y-y),by unfold z;ring⟩,?_,fun h => (disj e h).elim⟩
    · unfold Y; linarith [mul_pos ht zp]
    · unfold Y; linarith
    · intro h; unfold disc at h ⊢; unfold Y z; rw [← h]; ring
  · let z := b*t*y-x
    have zp : 0 < z := by
      apply sub_pos.mpr
      by_contra! h
      have h2 := pow_le_pow_left₀ B.le h 2
      unfold disc at e
      nlinarith only [h2,e,by2,hi]
    have yz : t*z < y := by
      by_contra! bad
      unfold z at bad
      have bt2 := le_mul_of_one_le_right bp.le ht2
      have h2 := pow_le_pow_left₀ (mul_nonneg ht.le hx)
        (show t*x ≤ (b*t^2-1)*y by linarith only [bad]) 2
      have h3 := le_mul_of_one_le_right (show 0 ≤ b*t^2-1 by omega) hy2
      have h4 := mul_lt_mul_of_pos_right lo (sq_pos_of_pos ht)
      unfold disc at e
      have h5 := congrArg (fun a : ℤ => a*t^2) e
      nlinarith only [h2,h3,h4,h5,ht2]
    let Y := 2*t*z-y
    refine ⟨b*t*Y-z,Y,abs_lt.mpr ⟨?_,?_⟩,⟨2*z,by unfold Y; ring⟩,
      Or.inl ⟨b*(Y-y),by unfold z;ring⟩,fun h => (disj h e).elim,?_⟩
    · unfold Y; linarith [mul_pos ht zp]
    · unfold Y; linarith
    · intro h; unfold disc at h ⊢; unfold Y z; rw [← h]; ring

theorem smallNorm {b t x y C D : ℤ} (hb : 1 < b) (ht : 0 < t)
    (lo : 1-b < C) (hi : C < b) (hd : D = disc b t ∨ D = disc (-b) t)
    (e : x^2-D*y^2=C) : t ∣ y ∧ ∃ a, C=a^2 ∧ t ∣ x-a := by
  suffices H : ∀ k : ℕ, ∀ u v : ℤ, |v| < (k : ℤ) → u^2-D*v^2=C →
      t ∣ v ∧ ∃ a, C=a^2 ∧ t ∣ u-a by
    exact H (y.natAbs+1) x y (by simp) e
  intro k
  induction k with
  | zero => intro u v h; have := abs_nonneg v; omega
  | succ k ih =>
    intro u v h f
    by_cases v0 : v = 0
    · subst v; simp at f; exact ⟨dvd_zero _,u,f.symm,by simp⟩
    have g : |u|^2-D*|v|^2=C := by simpa only [sq_abs] using f
    obtain ⟨X,Y,hY,dy,hX,hp,hn⟩ := narrow hb ht (abs_nonneg u) (abs_pos.mpr v0) lo hi
      (by rcases hd with rfl|rfl; exact Or.inl g; exact Or.inr g)
    have E : X^2-D*Y^2=C := by rcases hd with rfl|rfl; exact hp g; exact hn g
    obtain ⟨dd,a,ha,da⟩ := ih X Y (by omega) E
    constructor
    · have hv : t ∣ |v| := by simpa using dvd_sub dy dd
      simpa using hv
    have H : ∃ z, C=z^2 ∧ t ∣ |u|-z := by
      rcases hX with h₁|h₂
      · refine ⟨a,ha,?_⟩
        rw [show |u|-a = (X-a)-(X-|u|) by ring]
        exact dvd_sub da h₁
      · refine ⟨-a,by rw [neg_sq,ha],?_⟩
        rw [show |u|- -a = (X+|u|)-(X-a) by ring]
        exact dvd_sub h₂ da
    obtain ⟨z,hz,dz⟩ := H
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu] at dz
      exact ⟨z,hz,dz⟩
    · rw [abs_of_nonpos hu] at dz
      exact ⟨-z,by rw [neg_sq,hz],by rw [show u- -z= -(-u-z) by ring];exact dvd_neg.mpr dz⟩

#print axioms smallNorm
end PellBarrier
