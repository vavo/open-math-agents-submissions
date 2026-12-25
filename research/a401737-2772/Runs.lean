import Returns
namespace Escape
variable {T : ℕ → ℕ → ℕ}

theorem symmetric (h : Good T) (x y : ℕ) : T x y=T y x := by
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    have flip (c : ℕ) (d : ℕ) (e : 0<d) (f : d≤x) (g : d≤y) :
        Triple T x y c d ↔ Triple T y x c d := by
      unfold Triple
      rw [ih _ (by omega) (x-d) y rfl, ih _ (by omega) x (y-d) rfl,
          ih _ (by omega) (x-d) (y-d) rfl]
      simp only [e,f,g,true_and,and_left_comm]
    rcases lt_trichotomy (T x y) (T y x) with hl|he|hg
    · obtain ⟨d,t⟩ := lower h hl
      exact ((h x y).1 ⟨d,(flip _ _ t.1 t.2.2.1 t.2.1).mpr t⟩).elim
    · exact he
    · obtain ⟨d,t⟩ := lower h hg
      exact ((h y x).1 ⟨d,(flip _ _ t.1 t.2.1 t.2.2.1).mp t⟩).elim

lemma different (h : Good T) {x y : ℕ} (hl : x<y) (hx : T x x=T y y) :
    T x y ≠ T x x := by
  intro e
  apply (h y y).1
  refine ⟨y-x,by omega,by omega,by omega,?_⟩
  rw [show y-(y-x)=x by omega,symmetric h y x,e,hx]
  exact ⟨rfl,rfl,rfl⟩

def Run (T : ℕ → ℕ → ℕ) (c a L : ℕ) := ∀ i≤L, T (a+i) (a+i)=c

/-- A run of one color reaching a finite threshold puts a uniform upper
bound on the length of every later run of that color. -/
theorem forbidden_pair (h : Good T) (c : ℕ) :
    ∃ R : ℕ, ∀ a y : ℕ, Run T c a R → a+R<y → ¬ Run T c y (a+R+R) := by
  obtain ⟨R,g⟩ := boundedCorners (Fin (c+2))
  refine ⟨R,?_⟩
  intro a y left hy right
  let C (u v : ℕ) := cap (c+1) (T (a+u) (y+a+R+v))
  obtain ⟨u,v,d,hd,hu,hv,l₁,_,l₃,l₄⟩ := g C
  unfold C at l₁ l₃ l₄
  rw [← add_assoc a u d] at l₁ l₄
  rw [← add_assoc (y+a+R) (v+d) d] at l₃ l₄
  have hh := high h hd l₄ l₁ l₃
  obtain ⟨s,_,hs,_,_,e,_⟩ := lower h (show c<T (a+u) (y+a+R+(v+d)) by omega)
  have hr := right (a+R+(v+d)-s) (by omega)
  rw [show y+(a+R+(v+d)-s)=y+a+R+(v+d)-s by omega] at hr
  exact different h (by omega : a+u<y+a+R+(v+d)-s) ((left u hu).trans hr.symm)
    (e.trans (left u hu).symm)

theorem bounded_runs (h : Good T) (c : ℕ) :
    ∃ B : ℕ, ∀ x, ¬Run T c x B := by
  obtain ⟨R,g⟩ := forbidden_pair h c
  by_cases ex : ∃ x, Run T c x R
  · obtain ⟨a,ha⟩ := ex
    refine ⟨2*a+3*R+1,?_⟩
    intro x hx
    apply g a (x+(a+R+1)) ha (by omega)
    intro i hi
    rw [add_assoc]
    exact hx _ (by omega)
  exact ⟨R,fun x hx => ex ⟨x,hx⟩⟩
#print axioms bounded_runs
end Escape
