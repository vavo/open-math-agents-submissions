import Cute
namespace Cute
abbrev Vec := ℤ × ℤ
def det (x y : Vec) : ℤ := x.1*y.2-x.2*y.1
def nextV (x y : Vec) : Vec := (2*y.1-x.1,2*y.2-x.2)
def Orient (x y : Vec) := x=y ∨ x=-y

theorem slopeDet {P : ℤ → ℤ} (x y : Vec) (i j : ℤ)
    (hx : ∀ z, x.1*z+x.2 ∣ P z+i) (hy : ∀ z, y.1*z+y.2 ∣ P z+j)
    (h : ∃ u v : ℤ, u*x.1+v*y.1=1) : det x y ∣ j-i := by
  obtain ⟨u,v,h⟩ := h
  let z := -(u*x.2+v*y.2)
  have dx : det x y ∣ x.1*z+x.2 := by
    refine ⟨-v,?_⟩
    unfold z det
    linear_combination -x.2*h
  have dy : det x y ∣ y.1*z+y.2 := by
    refine ⟨u,?_⟩
    unfold z det
    linear_combination -y.2*h
  simpa using dvd_sub (dy.trans (hy z)) (dx.trans (hx z))

lemma solve {x y z w : Vec} (h : det x y ≠ 0) (h₁ : det x z = det x w)
    (h₂ : det y z = det y w) : z=w := by
  apply Prod.ext
  · apply mul_left_cancel₀ h
    unfold det at *
    linear_combination y.1*h₁ - x.1*h₂
  · apply mul_left_cancel₀ h
    unfold det at *
    linear_combination y.2*h₁ - x.2*h₂

lemma sign {a : ℤ} (h : a ∣ 1) : a=1 ∨ a= -1 := by
  have := Int.natAbs_le_of_dvd_ne_zero h (by decide)
  have hz : a ≠ 0 := by rintro rfl; simp at h
  omega

lemma twice {x y z : Vec} (h : det x y ∣ 1) (g : det y z ∣ 1)
    (d : det x z ∣ 2) (hx : Odd x.1) (hy : Odd y.1) (hz : Odd z.1) :
    det x z = 2 ∨ det x z = -2 := by
  have := Int.natAbs_le_of_dvd_ne_zero d (by decide)
  have ne : det x z ≠ 0 := by intro he; simp [he] at d
  have a := sign h
  have b := sign g
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw⟩ := hz
  have he : det x z = det x y + det y z +
      2*(u*(z.2-y.2)+v*(x.2-z.2)+w*(y.2-x.2)) := by
    unfold det;rw [hu,hv,hw];ring
  omega

lemma finishTriple {x y z : Vec} (h : det x y ∣ 1) (g : det y z ∣ 1)
    (e : det x z = 2*det y z) : Orient z (nextV x y) := by
  have h₀ := sign h
  have h₁ := sign g
  have ne : det x y ≠ 0 := by omega
  by_cases hh : det x y = det y z
  · left
    apply solve ne
    · rw [e,← hh]; unfold det nextV; dsimp; ring
    · rw [← hh]; unfold det nextV; dsimp; ring
  · have h' : det y z = -det x y := by omega
    right
    apply solve ne
    · rw [e,h']; simp [det,nextV]; ring
    · rw [h']; simp [det,nextV]; ring

lemma start {x y z : Vec} (h : det x y ∣ 1) (g : det y z ∣ 1)
    (d : det x z ∣ 2) (hx : Odd x.1) (hy : Odd y.1) (hz : Odd z.1) :
    ∃ y', Orient y y' ∧ Orient z (nextV x y') := by
  have h₂ := twice h g d hx hy hz
  have h₁ := sign g
  by_cases e : det x z = 2*det y z
  · exact ⟨y,.inl rfl,finishTriple h g e⟩
  · have n1 : det x (-y) = -det x y := by simp [det];ring
    have n2 : det (-y) z = -det y z := by simp [det];ring
    exact ⟨-y,.inr (neg_neg _).symm,finishTriple
      (by rw [n1]; exact neg_dvd.mpr h) (by rw [n2]; exact neg_dvd.mpr g) (by omega)⟩

theorem extend {x y z t : Vec} (eq : z=nextV x y)
    (h : det y z ∣ 1) (g : det z t ∣ 1)
    (d : det y t ∣ 2) (f : det x t ∣ 3)
    (hy : Odd y.1) (hz : Odd z.1) (ht : Odd t.1) :
    Orient t (nextV y z) := by
  have e : det x t = 2*det y t-det z t := by rw [eq]; unfold det nextV; dsimp; ring
  have hf := Int.natAbs_le_of_dvd_ne_zero f (by decide)
  have h₂ := twice h g d hy hz ht
  have h₁ := sign g
  exact finishTriple h g (by omega)

#print axioms start
#print axioms extend
#print axioms slopeDet
end Cute
