import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace OMA.S_mo_193603

/-- Positive solutions have a reduced representative, regardless of the size
of the original pair. Use the sum of the two coordinates for descent. -/
theorem reduced (k E : ℤ) (hE : 0 ≤ E)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (he : x^2 + y^2 + E = k*x*y) :
    ∃ u v : ℤ, 0 < u ∧ u ≤ v ∧ 2*v ≤ k*u ∧ (k-2)*u^2 ≤ E ∧
      u^2 + v^2 + E = k*u*v := by
  suffices aux : ∀ (n : ℕ) (a b : ℤ), a+b ≤ n → 0 < a → a ≤ b →
      a^2 + b^2 + E = k*a*b →
      ∃ u v : ℤ, 0 < u ∧ u ≤ v ∧ 2*v ≤ k*u ∧ (k-2)*u^2 ≤ E ∧
        u^2 + v^2 + E = k*u*v by
    rcases le_total x y with h | h
    · exact aux (x+y).toNat x y (by omega) hx h he
    · exact aux (x+y).toNat y x (by omega) hy h (by nlinarith)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b hn ha hab eqn
    by_cases h : 2*b ≤ k*a
    · refine ⟨a,b,ha,hab,h,?_,eqn⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ k*a-a-b by omega)]
    let c := k*a-b
    have hc : 0 < c := by
      by_contra! hn'
      have ht := mul_nonpos_of_nonpos_of_nonneg hn' (show 0 ≤ b by omega)
      dsimp [c] at ht
      nlinarith [sq_pos_of_pos ha]
    have hc' : c < b := by unfold c; omega
    have hsol : a^2 + c^2 + E = k*a*c := by
      unfold c
      nlinarith
    rcases le_total a c with ht | ht
    · exact ih a c (by omega) ha ht hsol
    · exact ih c a (by omega) hc ht (by nlinarith)

theorem square_return (g j p q r B D : ℤ)
    (hq : 0 < q) (hr : 0 < r) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h1 : p^2 + B = j*q*r) (h2 : q^2 + r^2 + D = (g*p)^2) :
    let k := g^2*j
    let E := g^2*B+D
    ∃ u v : ℤ, 0 < u ∧ u ≤ v ∧ 2*v ≤ k*u ∧ (k-2)*u^2 ≤ E ∧
      u^2 + v^2 + E = k*u*v := by
  apply reduced _ _ (by positivity) q r hq hr
  · nlinarith [congrArg (fun z => g^2*z) h1]


#print axioms square_return
end OMA.S_mo_193603
