import Quartic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
namespace Sun
abbrev F := ZMod 3

lemma cubeF (x : F) : x^3 = x := by revert x; decide
lemma sqF (x : F) (hx : x ≠ 0) : x^2 = 1 := by revert hx x; decide
lemma md (x : ℤ) : (x : F) = 0 ↔ 3 ∣ x := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x 3

lemma cubes (y z : ℤ) (h : 3 ∣ y+z) : 9 ∣ y^3+z^3 := by
  obtain ⟨q,hq⟩ := h
  rw [show z=3*q-y by omega]
  exact ⟨3*q^3-3*q^2*y+q*y^2,by ring⟩

lemma addF (y z : ℤ) (h : 3 ∣ y^3+z^3) : 3 ∣ y+z := by
  rw [← md] at h ⊢
  simpa only [Int.cast_add, Int.cast_pow, cubeF] using h

lemma origin (x y z m : ℤ) (h0 : m+x^2=y^3+z^3) (h3 : 3 ∣ m) (h9 : ¬9 ∣ m) :
    (x : F) ≠ 0 ∧ (y : F)+z=1 := by
  have unit : (x : F) ≠ 0 := by
    intro hx
    obtain ⟨r,hr⟩ := (md x).mp hx
    have u : 9 ∣ x^2 := ⟨r^2,by rw [hr];ring⟩
    have := cubes y z (addF _ _ (by omega))
    omega
  have e := congrArg (fun i : ℤ => (i : F)) h0
  simp only [Int.cast_add,Int.cast_pow,cubeF,(md m).mpr h3,zero_add,sqF _ unit] at e
  exact ⟨unit,e.symm⟩

end Sun
