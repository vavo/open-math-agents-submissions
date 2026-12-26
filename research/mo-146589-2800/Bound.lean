import Gap
namespace Gap

set_option maxHeartbeats 1600000

def a (x : ℤ) := 440*x^7+1336*x^6+2552*x^5+3015*x^4+2584*x^3+1442*x^2+536*x+79
def b (x : ℤ) := 1248*x^6+3064*x^5+4792*x^4+3552*x^3+1446*x^2-168*x-214
def c (x : ℤ) := 384*x^5+2016*x^4+2696*x^3+360*x^2-24*x+303
def d (x : ℤ) := 64*x^4+512*x^3+1056*x^2+584*x-152
def e (x : ℤ) := 128*x^2+128*x+32

lemma coefficients {x : ℤ} (hx : 32 ≤ x) :
    a x ≤ 1024*x^7 ∧ 0 ≤ b x ∧ b x ≤ 3072*x^6 ∧
    0 ≤ c x ∧ c x ≤ 3072*x^5 ∧ 0 ≤ d x ∧ d x ≤ 256*x^4 ∧ e x ≤ 256*x^2 := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ x=32+z := ⟨x-32,by omega,by omega⟩
  unfold a b c d e
  repeat' constructor
  all_goals apply sub_nonneg.mp; ring_nf; positivity

lemma envelope {x y t : ℤ} (hx : 32 ≤ x) (hy : 0 ≤ y) (le : y ≤ x^2)
    (eq : F x y = t * D x y) :
    D x y ^ 2 ≤ 1024*x^4*(x+y)^3 := by
  have id : E x y t * D x y ^ 2 =
      -a x + b x*y - c x*y^2 + d x*y^3 - e x*y^4 + 64*y^5 := by
    unfold E
    rw [show ∀ u v w : ℤ, (u-v*t+t^2)*w^2 = u*w^2-v*(t*w)*w+(t*w)^2 by intros; ring,
      ← eq]
    unfold a b c d e D F
    ring
  obtain ⟨ha,hb,hB,hc,hC,hd,hD,hE⟩ := coefficients hx
  have xp : 0 ≤ x := by omega
  have hh : y^2 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ x^2+y by positivity)]
  have ha0 : 0 ≤ a x := by unfold a; positivity
  have he0 : 0 ≤ e x := by unfold e; positivity
  have nne := nonsquare x y t
  rcases (show E x y t ≥ 1 ∨ E x y t ≤ -1 by omega) with h|h
  · linarith only [id, mul_le_mul_of_nonneg_right h (sq_nonneg (D x y)), ha0,
      mul_le_mul_of_nonneg_right hB hy, mul_nonneg hc (sq_nonneg y),
      mul_le_mul_of_nonneg_right hD (show 0 ≤ y^3 by positivity),
      mul_nonneg he0 (show 0 ≤ y^4 by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ y^3 by positivity),
      show 0 ≤ x^7 by positivity, show 0 ≤ x^5*y^2 by positivity, show 0 ≤ x^4*y^3 by positivity]
  · have he : e x*y ≤ 256*x^4 := by
      nlinarith only [mul_le_mul_of_nonneg_left le he0, mul_le_mul_of_nonneg_right hE (sq_nonneg x)]
    linarith only [id, mul_le_mul_of_nonneg_right h (sq_nonneg (D x y)), ha,
      mul_nonneg hb hy, mul_le_mul_of_nonneg_right hC (sq_nonneg y),
      mul_nonneg hd (show 0 ≤ y^3 by positivity),
      mul_le_mul_of_nonneg_right he (show 0 ≤ y^3 by positivity),
      show 0 ≤ y^5 by positivity, show 0 ≤ x^6*y by positivity, show 0 ≤ x^4*y^3 by positivity]

#print axioms envelope
end Gap
