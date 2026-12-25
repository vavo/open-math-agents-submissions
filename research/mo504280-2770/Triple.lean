import Cute
import Mathlib.Tactic.IntervalCases
namespace Cute
open OMA.S_mo_504280

def Small (x : ℕ) := (Nat.digits 12 x).all (· ≤ 4) = true
def Large (y : ℕ) := (Nat.digits 12 y).all (5 ≤ ·) = true

lemma addSmall {x d : ℕ} (h : Small x) (hx : 0 < x) (hd : d ≤ 4) :
    Small (d+12*x) := by
  unfold Small at *
  rw [Nat.digits_add _ (by decide) d x (by omega) (.inr hx.ne')]
  simp [hd,h]

lemma addLarge {x d : ℕ} (h : Large x) (hx : 0 < x) (hd : 5 ≤ d) (he : d < 12) :
    Large (d+12*x) := by
  unfold Large at *
  rw [Nat.digits_add _ (by decide) d x he (.inr hx.ne')]
  simp [hd,h]

lemma padLeft {a : ℕ} (h : Small a) (ha : 0<a) (k : ℕ) : Small (a*12^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [show a*12^(k+1)=0+12*(a*12^k) by ring]
    exact addSmall ih (by positivity) (by decide)

lemma padRight {c : ℕ} (h : Large (c-1)) (hc : 2≤c) (k : ℕ) :
    Large (c*12^k-1) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have := Nat.le_mul_of_pos_right c (show 0 < (12:ℕ)^k by positivity)
    rw [pow_succ,← mul_assoc,show c*12^k*12-1=11+12*(c*12^k-1) by omega]
    exact addLarge ih (by omega) (by decide) (by decide)

def Strong (T n : ℕ) := ∃ x y : ℕ, T < x ∧ T < y ∧ x*y=n ∧ Small x ∧ Large y

lemma Strong.cute {T n : ℕ} (ht : 1≤T) (h : Strong T n) : IsCute 12 n := by
  obtain ⟨x,y,hx,hy,he,hs,hl⟩ := h
  refine ⟨x,y,by omega,by omega,he,List.disjoint_left.mpr ?_⟩
  simp [Small,Large] at hs hl
  intro d hd he'
  have := hs d hd
  have := hl d he'
  omega

def center (T : ℕ) := 1685040*T^2+5662*T-26

theorem triple (k : ℕ) :
    let T := 12^(k+2)
    ∀ i < 3, Strong T (center T+i) := by
  intro T i hi
  have ht : 144 ≤ T := by unfold T; rw [pow_add]; exact Nat.le_mul_of_pos_left 144 (by positivity)
  have hp : 0 < (12:ℕ)^k := by positivity
  have he : T=12^k*144 := by unfold T;rw [pow_add]; rfl
  have hl : center T+26=1685040*T^2+5662*T := by unfold center; omega
  interval_cases i
  · refine ⟨168*T+1,10030*T-26,by omega,by omega,?_,?_,?_⟩
    · have eq : (168*T+1)*(10030*T-26)+26=1685040*T^2+5662*T := by
        rw [Nat.mul_sub]
        ring_nf; omega
      omega
    · rw [show 168*T+1=1+12*(0+12*(168*12^k)) by omega]
      exact addSmall (addSmall (padLeft (by unfold Small; decide +kernel) (by decide) k)
        (by omega) (by decide)) (by omega) (by decide)
    · rw [show 10030*T-26=10+12*(9+12*(10030*12^k-1)) by omega]
      exact addLarge (addLarge (padRight (by unfold Large; decide +kernel) (by decide) k)
        (by omega) (by decide) (by decide)) (by omega) (by decide) (by decide)
  · refine ⟨170*T+1,9912*T-25,by omega,by omega,?_,?_,?_⟩
    · have eq : (170*T+1)*(9912*T-25)+25=1685040*T^2+5662*T := by
        rw [Nat.mul_sub]
        ring_nf; omega
      omega
    · rw [show 170*T+1=1+12*(0+12*(170*12^k)) by omega]
      exact addSmall (addSmall (padLeft (by unfold Small; decide +kernel) (by decide) k)
        (by omega) (by decide)) (by omega) (by decide)
    · rw [show 9912*T-25=11+12*(9+12*(9912*12^k-1)) by omega]
      exact addLarge (addLarge (padRight (by unfold Large; decide +kernel) (by decide) k)
        (by omega) (by decide) (by decide)) (by omega) (by decide) (by decide)
  · refine ⟨2065*T+12,816*T-2,by omega,by omega,?_,?_,?_⟩
    · have eq : (2065*T+12)*(816*T-2)+24=1685040*T^2+5662*T := by
        rw [Nat.mul_sub]
        ring_nf; omega
      omega
    · rw [show 2065*T+12=0+12*(1+12*(2065*12^k)) by omega]
      exact addSmall (addSmall (padLeft (by unfold Small; decide +kernel) (by decide) k)
        (by omega) (by decide)) (by omega) (by decide)
    · rw [show 816*T-2=10+12*(11+12*(816*12^k-1)) by omega]
      exact addLarge (addLarge (padRight (by unfold Large; decide +kernel) (by decide) k)
        (by omega) (by decide) (by decide)) (by omega) (by decide) (by decide)
theorem three (k : ℕ) : ∀ i < 3, IsCute 12 (center (12^(k+2))+i) := by
  intro i hi
  exact Strong.cute (Nat.succ_le_of_lt (by positivity)) (triple k i hi)
#print axioms three
#print axioms triple
end Cute
