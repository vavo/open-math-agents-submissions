import Mathlib.Algebra.Group.Hom.Basic

namespace TraceStep

variable {V : Type*} [AddCommGroup V] (R S X T W : V →+ V)

def splitS (v : V × V) : V × V :=
  let a := T v.1 + X (S v.2)
  (a, R (a + v.2))

variable (two : ∀ x : V, x + x = 0)
  (tr : ∀ x, T x = R x + X (S (R x)))

include two tr in
theorem square (e b : V) :
    splitS R S X T (splitS R S X T (e,b)) =
      (R (T e) + (R (X (S b)) + X (S (R b))), R (T b)) := by
  have cancel (x y : V) : x + (x + y) = y := by rw [← add_assoc, two, zero_add]
  have step (a b : V) : T a + X (S (R (a+b))) = R a + X (S (R b)) := by
    rw [tr, map_add R, map_add S, map_add X, add_assoc, cancel]
  simp only [splitS, step]
  apply Prod.ext
  · simp only [map_add, add_assoc]
  · dsimp
    rw [map_add R (T e + _), add_comm (R (T e + _)) (R b),
        add_comm (R b) (R (T e + _)), add_left_comm, ← add_assoc,
        cancel, add_comm, ← tr]

def splitRT (a b : V) : V × V :=
  let v := X (S a)
  let u := X a + X (S b) + X (R v)
  (u + X (S v), W (S (S v)) + R (u + X (S v)))

variable (shift : ∀ x, R (X x) + S (X x) = W (S x))
  (inj : Function.Injective X)
  (Y : V →+ V) (inv : ∀ x y, x + W (S (S x)) = y ↔ x = Y y)

variable (winj : Function.Injective W)

include two shift inj winj inv in
theorem eliminate (a b : V) :
    splitRT R S X W a b = (0,0) ↔ a = Y (S b) ∧ S (S (X (S (Y (S b))))) = 0 := by
  have x0 (t : V) : X t = 0 ↔ t = 0 := by rw [← map_zero X, inj.eq_iff, map_zero]
  have w0 (t : V) : W t = 0 ↔ t = 0 := by rw [← map_zero W, winj.eq_iff, map_zero]
  have aux (t u : V) : t + u = 0 ↔ t = u := by
    constructor
    · intro h
      calc
        t = t + (u+u) := by rw [two, add_zero]
        _ = u := by rw [← add_assoc, h, zero_add]
    · rintro rfl
      exact two t
  have key : X a + X (S b) + X (R (X (S a))) + X (S (X (S a))) = 0 ↔ a = Y (S b) := by
    rw [add_assoc _ (X (R _)), ← map_add X (R _) (S _), shift, ← map_add X a (S b), ← map_add X,
      x0, add_right_comm, aux, inv]
  simp only [splitRT, Prod.mk.injEq]
  constructor
  · rintro ⟨h, k⟩
    rw [h, map_zero, add_zero, w0] at k
    exact ⟨key.mp h, by rwa [← key.mp h]⟩
  · rintro ⟨rfl, k⟩
    exact ⟨key.mpr rfl, by rw [key.mpr rfl, k, map_zero, map_zero, add_zero]⟩

include two tr in
theorem square_test :
    (∀ v, splitS R S X T (splitS R S X T v) = (0,0) → v = (0,0)) ↔
    ∀ a, R (T a) = 0 → a = 0 := by
  constructor
  · intro h a ha
    have hh := h (a,0) (by rw [square R S X T two tr, ha]; simp)
    exact (Prod.mk.inj hh).1
  · rintro h ⟨a,b⟩ hv
    rw [square R S X T two tr, Prod.mk.injEq] at hv
    have hb := h b hv.2
    subst b
    have ha := hv.1
    simp only [map_zero, add_zero] at ha
    rw [h a ha]

include two shift inj winj inv in
theorem elimination_test :
    (∀ a b, splitRT R S X W a b = (0,0) → (a,b) = (0,0)) ↔
    ∀ b, S (S (X (S (Y (S b))))) = 0 → b = 0 := by
  have step := eliminate R S X W two shift inj Y inv winj
  constructor
  · intro h b hb
    exact (Prod.mk.inj (h _ b ((step _ b).mpr ⟨rfl,hb⟩))).2
  · intro h a b hv
    obtain ⟨ha,hb⟩ := (step a b).mp hv
    rw [ha, h b hb, map_zero, map_zero]

#print axioms square_test
#print axioms elimination_test
#print axioms square
#print axioms eliminate
end TraceStep
