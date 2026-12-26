import Cover
namespace Families
def M : ℕ := 186624000
def base (r : ℕ) := 121794+186624*r
def top : ℕ := 246550767810

def checks (r b : ℕ) (bad : List ℕ) : ℕ → List Entry → Bool
 | i, [] => decide (i=b)
 | i, e::es =>
    (decide (i ∈ bad) || (e.valid && decide (e.n ≤ top ∧
      e.step ∣ M*b ∧ (base r+M*i)%e.step = e.n%e.step))) &&
    checks r b bad (i+1) es

theorem inferAt (r b : ℕ) (bad : List ℕ) (j : ℕ) (big : top ≤ base r + M*j)
    (i : ℕ) (es : List Entry) (checked : checks r b bad i es = true)
    (hi : i ≤ j%b) (hb : 0 < b) :
    j%b ∈ bad ∨ Has (base r + M*j) := by
  induction es generalizing i with
  | nil =>
    simp [checks] at checked
    exact False.elim ((Nat.not_le_of_lt (Nat.mod_lt j hb)) (checked ▸ hi))
  | cons e es ih =>
    rw [checks,Bool.and_eq_true] at checked
    by_cases eq : i = j%b
    · simp only [Bool.or_eq_true] at checked; rcases checked.1 with miss | ok
      · exact .inl (eq ▸ of_decide_eq_true miss)
      rw [Bool.and_eq_true] at ok; obtain ⟨v,w⟩ := ok
      obtain ⟨sm,dvd,x⟩ := of_decide_eq_true w
      refine .inr (e.sound v _ ⟨sm.trans big,?_⟩)
      obtain ⟨c,hc⟩ := dvd
      have heq : base r + M*j = (base r + M*i) + e.step*(c*(j/b)) := by
        rw [eq, ← mul_assoc e.step, ← hc, mul_assoc M b, add_assoc,
          ← mul_add, Nat.mod_add_div]
      rw [heq, Nat.add_mul_mod_self_left, x]
    · exact ih (i+1) checked.2 (by omega)

def admits (r b : ℕ) (bad : List ℕ) :=
  ∀ j, top ≤ base r + M*j → ¬ Has (base r + M*j) → j%b ∈ bad

theorem applyTable (r b : ℕ) (bad : List ℕ) (L : List Entry) (hb : 0 < b)
    (ck : checks r b bad 0 L = true) : admits r b bad := by
  intro j big fail
  exact (inferAt r b bad j big 0 L ck (by omega) hb).resolve_right fail
#print axioms applyTable
end Families
