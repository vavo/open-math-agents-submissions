import Record
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ}

lemma ratio {a b u v : ℕ} (p : 0 < v) (q : 999*v ≤ 1000*u)
    (r : a*u^3 ≤ b*v^3) : 997*a ≤ 1000*b := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 1000000*v^3 by positivity)
  have e := Nat.mul_le_mul_left a (Nat.pow_le_pow_left q 3)
  nlinarith only [e,r,Nat.zero_le (a*v^3)]

def Crash (T : ℕ → ℕ → ℕ) (v i : ℕ) :=
  i+3 ≤ v ∧ 100*(T (v-1) 0 + T (i-1) 0) ≤ T i 1 ∧
  100*T (v-2) 0 ≥ 197*T i 1 ∧ 100*T (i-2) 0 ≥ 197*T i 1

theorem crash (h : IsZorach T) (m B : ℕ) :
    ∃ v ≥ B, m < T (v+1) 0 ∧
      ∀ i j k, i ≤ v → 999*v ≤ 1000*i → j ≤ i → k ≤ j → (k=1 ∨ k=2) →
      rowFrom T (v+1) m k = T i j → k=1 ∧ j=1 ∧ Crash T v i := by
  obtain ⟨A,t⟩ := beyond h (10000*m)
  obtain ⟨v,b,small⟩ := record h (B+A+10000)
  have tv := t v (by omega)
  have prev := t (v-1) (by omega)
  have cut : 10000*m < score T v := by unfold score;omega
  refine ⟨v,by omega,by have := t (v+1) (by omega);omega,?_⟩
  intro i j k iv bound ji kj e hit
  have near : ∀ u, u ≤ v → 999*v ≤ 1000*u+1000 → 996*score T v ≤ 1000*score T u := by
    intro u uv ub
    have q : 4994*v ≤ 5000*u := by omega
    have vp : 0 < v := by omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 125000000*v^3 by positivity)
    have g := Nat.mul_le_mul_left (score T v) (Nat.pow_le_pow_left q 3)
    nlinarith only [g,small u uv,Nat.zero_le (score T v*v^3)]
  have lo := ratio (by omega : 0 < v) bound (small i iv)
  have lop := near (i-1) (by omega) (by omega)
  have pv := near (v-1) (by omega) (by omega)
  rcases e with rfl|rfl
  · have pay := payOne h kj ji hit
    have same : j=1 := by
      by_contra!
      have extra := oldTwo h (show 2 ≤ j by omega) ji
      simp only [rowFrom,Nat.add_sub_cancel] at hit
      unfold score at lo lop cut pay
      rw [show i-1-1=i-2 by omega] at lop
      omega
    subst j
    simp only [rowFrom,Nat.add_sub_cancel] at hit
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · by_contra!
      rcases (show i = v ∨ i = v-1 ∨ i = v-2 by omega) with he|he|he
      · subst i;omega
      · subst i;unfold score at lo pay cut;omega
      · subst i;unfold score at pv pay cut lo;rw [show v-1-1=v-2 by omega] at pv;omega
    · unfold score at lo pay cut;omega
    · unfold score at lo pay cut pv;rw [show v-1-1=v-2 by omega] at pv;omega
    · unfold score at lo pay cut lop;rw [show i-1-1=i-2 by omega] at lop;omega
  · have := payTwo h kj ji (by omega) hit
    omega
#print axioms crash
end OMA.S_oeis_a035312
