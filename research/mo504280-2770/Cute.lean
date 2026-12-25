import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace OMA.S_mo_504280

/-- Both factors exceed one and have no digit in common in base `b`. -/
def IsCute (b n : ℕ) : Prop :=
  ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x * y = n ∧
    List.Disjoint (Nat.digits b x) (Nat.digits b y)

end OMA.S_mo_504280
namespace Cute
def X (d : ℕ) : Prop := d ≤ 1 ∨ 5 ≤ d ∧ d ≤ 6
def Y (d : ℕ) : Prop := 2 ≤ d ∧ d ≤ 4
instance (d : ℕ) : Decidable (X d) := by unfold X; infer_instance
instance (d : ℕ) : Decidable (Y d) := by unfold Y; infer_instance

def Good (A : ℕ → Prop) (x : ℕ) : Prop := ∀ d ∈ Nat.digits 7 x, A d
def Block (A : ℕ → Prop) (k x : ℕ) : Prop :=
  ∀ z, Good A z → Good A (x + 7^k*z)

lemma prepend {A : ℕ → Prop} {a z : ℕ} (ha : A a) (h : a < 7) (hz : Good A z) :
    Good A (a + 7*z) := by
  by_cases hw : a ≠ 0 ∨ z ≠ 0
  · unfold Good
    rw [Nat.digits_add 7 (by decide) a z h hw]
    simpa [Good] using And.intro ha hz
  · push Not at hw
    simp [hw.1,hw.2,Good]

lemma Block.extend {A : ℕ → Prop} {k x a : ℕ} (hx : Block A k x)
    (ha : A a) (h : a < 7) : Block A (k+1) (x+7^k*a) := by
  intro z hz
  convert hx _ (prepend ha h hz) using 1
  ring

def Covers (x y : ℕ) : Prop :=
  ∀ t : Fin 7, ∃ a b : Fin 7, X a ∧ Y b ∧ (a.val*y+b.val*x)%7=t.val

set_option maxHeartbeats 800000 in
lemma initial : ∀ r : Fin 7, r.val ≠ 0 → ∃ x y : Fin 7,
    X x ∧ Y y ∧ (x.val*y.val)%7 = r.val ∧
    ∀ t : Fin 7, ∃ a b : Fin 7, X a ∧ Y b ∧ (a.val*y.val+b.val*x.val)%7=t.val := by
  decide +kernel

end Cute
