import Uniform
namespace Escape
variable {T : ℕ → ℕ → ℕ}

def Repeats (T : ℕ → ℕ → ℕ) (x c : ℕ) : Prop := ∀ N, ∃ y≥N, T x y=c

/-- Some row in every sufficiently long arithmetic progression sees the
entire prescribed initial palette arbitrarily late. The length bound
does not depend on the start or stride. -/
theorem recurrent (h : Good T) (k : ℕ) :
    ∃ R : ℕ, ∀ a b : ℕ, 0<b →
      ∃ i≤R, ∀ c≤k, Repeats T (a+b*i) c := by
  classical
  obtain ⟨R,hr⟩ := boundedCorners (Fin (k+2))
  refine ⟨R,?_⟩
  intro a b hb
  have huge : ∃ i≤R, ∀ N : ℕ, ∃ y≥N, k+1 ≤ T (a+b*i) y := by
    by_contra! H
    have lt (i : Fin (R+1)) := H i.val (by omega)
    choose f hf using lt
    let N := Finset.univ.sup f
    let C (u v : ℕ) := cap (k+1) (T (a+b*u) (N+b*v))
    obtain ⟨u,v,d,hd,hu,_,l₁,_,l₃,l₄⟩ := hr C
    unfold C at l₁ l₃ l₄
    rw [show a+b*(u+d)=a+b*u+b*d by ring] at l₁ l₄
    rw [show N+b*(v+d+d)=N+b*(v+d)+b*d by ring] at l₃ l₄
    have hh := high h (Nat.mul_pos hb hd) l₄ l₁ l₃
    let I : Fin (R+1) := ⟨u,by omega⟩
    have hN : f I ≤ N := Finset.le_sup (f:=f) (Finset.mem_univ I)
    exact (Nat.not_lt.mpr hh) (hf I _ (by omega))
  obtain ⟨i,hi,unb⟩ := huge
  refine ⟨i,hi,?_⟩
  intro c hc N
  obtain ⟨y,hy,hh⟩ := unb (N+(a+b*i))
  obtain ⟨d,_,hd,_,_,e,_⟩ := lower h (show c<T (a+b*i) y by omega)
  exact ⟨y-d,by omega,e⟩

theorem no_long_failures (h : Good T) (k : ℕ) :
    ∃ R : ℕ, ∀ a b : ℕ, 0<b →
      (∀ i≤R, ¬Repeats T (a+b*i) (T (a+b*i) (a+b*i))) →
      ∃ i≤R, k < T (a+b*i) (a+b*i) := by
  obtain ⟨R,g⟩ := recurrent h k
  refine ⟨R,?_⟩
  intro a b hb no
  obtain ⟨i,hi,ret⟩ := g a b hb
  exact ⟨i,hi,lt_of_not_ge fun le => no i hi (ret _ le)⟩

/-- Sufficient for the exact upstream diagonal conclusion. -/
theorem from_failures (h : Good T)
    (F : ∀ R : ℕ, ∃ a b : ℕ, 0<b ∧
      ∀ i≤R, ¬Repeats T (a+b*i) (T (a+b*i) (a+b*i))) :
    ∀ k : ℕ, ∃ x : ℕ, T x x = k := by
  intro k
  obtain ⟨R,g⟩ := no_long_failures h k
  obtain ⟨a,b,hb,f⟩ := F R
  obtain ⟨i,_,hi⟩ := g a b hb f
  obtain ⟨d,_,_,_,_,_,e⟩ := lower h hi
  exact ⟨a+b*i-d,e⟩

#print axioms recurrent
#print axioms no_long_failures
#print axioms from_failures
end Escape
