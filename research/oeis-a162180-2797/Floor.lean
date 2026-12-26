import Rebound
namespace OMA.S_oeis_a162180

/-- One crossing from a low d via a high h to the next low e. -/
def Cross (m d h e : ℕ) : Prop :=
  AdjacentDivisors (m+d) d h ∧ AdjacentDivisors (m+d+h) e h

private theorem small {m d h : ℕ} (a : AdjacentDivisors m d h)
    (dv : 6 ∣ m) (b : d ≤ 3) : h ≤ 6 := by
  exact Nat.le_of_not_gt fun gt => a.2.2.2 ⟨6,dv,by omega,gt⟩

private theorem noFour {m d : ℕ} (a : AdjacentDivisors m d 6)
    (b : d ≤ 3) : ¬ 4 ∣ m :=
  fun dv => a.2.2.2 ⟨4,dv,by omega,by omega⟩

private theorem threeOdd {m h e k f : ℕ} (a : Cross m 3 h e)
    (c : Cross (m+3+h) e k f) (odd : ¬ 2 ∣ m)
    (el : 2 ≤ e) (eu : e ≤ 3) (fl : 2 ≤ f) (fu : f ≤ 3) : False := by
  obtain ⟨x,y⟩ := a
  obtain ⟨z,w⟩ := c
  have t := x.1
  have l := x.2.2.1
  have u := small x (by omega) (by omega)
  interval_cases h
  · have p : e = 2 := by
      have := y.1
      interval_cases e <;> omega
    subst e
    have kl := z.2.2.1
    have ku : k ≤ 3 := Nat.le_of_not_gt fun gt => z.2.2.2 ⟨3,by omega,by omega,gt⟩
    have wf := w.1
    have wf' := w.2.2.1
    interval_cases f <;> omega
  · have := y.1
    interval_cases e <;> omega
  · have := noFour x (by omega)
    have := noFour y eu
    omega

private theorem threeEven {m f k e h : ℕ} (a : Cross m f k e)
    (c : Cross (m+f+k) e h 3) (even : 2 ∣ (m+f+k+e+h))
    (el : 2 ≤ e) (eu : e ≤ 3) (fl : 2 ≤ f) (fu : f ≤ 3) : False := by
  obtain ⟨x,y⟩ := a
  obtain ⟨z,w⟩ := c
  have t := w.1
  have l := w.2.2.1
  have u := small w (by omega) (by omega)
  interval_cases h
  · have p : e = 2 := by
      have := z.1
      interval_cases e <;> omega
    subst e
    have kl := y.2.2.1
    have ku : k ≤ 3 := Nat.le_of_not_gt fun gt => y.2.2.2 ⟨3,by omega,by omega,gt⟩
    have xf := x.1
    have xf' := x.2.2.1
    interval_cases f <;> omega
  · have := z.1
    interval_cases e <;> omega
  · have := noFour w (by omega)
    have := noFour z eu
    omega

private theorem pair {m h : ℕ} (a : Cross m 2 h 2) :
    h = 4 ∧ ¬ 3 ∣ (m+2) ∧ ¬ 3 ∣ (m+2+h) := by
  obtain ⟨x,y⟩ := a
  have := x.1
  have := y.1
  have l := x.2.2.1
  obtain ⟨k,hk⟩ : 2 ∣ h := by omega
  have ku : k ≤ 2 := Nat.le_of_not_gt fun gt =>
    x.2.2.2 ⟨k,dvd_trans (by rw [hk]; exact dvd_mul_left _ _) x.2.1,gt,by omega⟩
  exact ⟨by omega, fun dv => x.2.2.2 ⟨3,dv,by omega,by omega⟩,
    fun dv => y.2.2.2 ⟨3,dv,by omega,by omega⟩⟩

theorem seven (m d h : ℕ → ℕ)
    (step : ∀ i, m (i+1) = m i + d i + h i)
    (traj : ∀ i, Cross (m i) (d i) (h i) (d (i+1))) :
    ¬ ∀ i : ℕ, i < 7 → 2 ≤ d i ∧ d i ≤ 3 := by
  intro b
  have mid (i : ℕ) (hi : i < 3) : d (i+2) = 2 := by
    have a := b (i+2) (by omega)
    by_contra hn
    have eq : d (i+2) = 3 := by omega
    by_cases par : 2 ∣ m (i+2)
    · have c := traj (i+1)
      rw [eq,step i] at c
      rw [step (i+1),step i] at par
      exact threeEven (traj i) c par (b _ (by omega)).1 (b _ (by omega)).2
        (b _ (by omega)).1 (b _ (by omega)).2
    · have c := traj (i+2)
      have v := traj (i+3)
      rw [step (i+2),eq] at v
      rw [eq] at c
      exact threeOdd c v par (b _ (by omega)).1 (b _ (by omega)).2
        (b _ (by omega)).1 (b _ (by omega)).2
  have x := traj 2
  have y := traj 3
  have r := step 2
  have t : d 2 = 2 := mid 0 (by decide)
  have u : d 3 = 2 := mid 1 (by decide)
  have v : d 4 = 2 := mid 2 (by decide)
  simp only [show 2+1 = (3:ℕ) by rfl,show 3+1 = (4:ℕ) by rfl] at x y r
  rw [t,u] at x
  rw [u,v] at y
  have p := x.1.2.1
  have q := y.1.2.1
  rw [(pair x).1] at p r
  rw [(pair y).1] at q
  omega

end OMA.S_oeis_a162180
#print axioms OMA.S_oeis_a162180.seven
