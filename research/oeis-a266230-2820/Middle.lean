import Center
namespace Sun
variable {a b c d e f g h i j m k : ℤ}

lemma Ray.inner (r : Ray a b c d e f g h i j m k) (hm : 3 ∣ m) (hn : ¬9 ∣ m) :
    3 ∣ g ∧ 3 ∣ j := by
  obtain ⟨hb,hc,_⟩ := r.lower
  obtain ⟨hd,hf,hg⟩ := r.high hm hn
  obtain ⟨_,he⟩ := origin a e h m r.c0 hm hn
  obtain ⟨B,rfl⟩ := (md _).mp hb
  obtain ⟨C,rfl⟩ := (md _).mp hc
  obtain ⟨D,rfl⟩ := (md _).mp hd
  have H : 3*(C^2+2*B*D) = e*g^2+f^2*g+h*j^2+i^2*j := by
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination r.c4
  have u := congrArg (fun x : ℤ => (x:F)) H
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,show (3:F)=0 by decide,
    zero_mul,eq_neg_of_add_eq_zero_left hf,eq_neg_of_add_eq_zero_left hg] at u
  have hj : (j:F)^2=0 := by linear_combination -u-(j:F)^2*he
  have j0 : (j:F)=0 := by simpa using hj
  rw [← md,← md]
  exact ⟨by simpa [j0] using hg,j0⟩

lemma boost (D G J : ℤ) (h : (3*D)^2 = (3*G)^3+(3*J)^3) :
    3 ∣ D ∧ (G:F)+J=0 := by
  have z : D^2=3*(G^3+J^3) := by
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination h
  have dvd : 3 ∣ D := by
    have b := (md _).mpr (show 3 ∣ D^2 from ⟨_,z⟩)
    rw [← md]
    simpa using b
  obtain ⟨L,rfl⟩ := dvd
  have u := addF G J (show 3 ∣ G^3+J^3 from ⟨L^2,by
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination -z⟩)
  exact ⟨dvd_mul_right _ _,by simpa only [Int.cast_add] using (md _).mpr u⟩

lemma Ray.middle (r : Ray a b c d e f g h i j m k) (hm : 3 ∣ m) (hn : ¬9 ∣ m) :
    3 ∣ f ∧ 3 ∣ i ∧ 9 ∣ c ∧ 9 ∣ d := by
  obtain ⟨hb,hc,_⟩ := r.lower
  obtain ⟨hd,hf,_⟩ := r.high hm hn
  obtain ⟨ha,he⟩ := origin a e h m r.c0 hm hn
  obtain ⟨B,rfl⟩ := (md _).mp hb
  obtain ⟨C,rfl⟩ := (md _).mp hc
  obtain ⟨D,rfl⟩ := (md _).mp hd
  obtain ⟨⟨G,rfl⟩,⟨J,rfl⟩⟩ := r.inner hm hn
  obtain ⟨⟨L,rfl⟩,hG⟩ := boost D G J r.c6
  have q : C^2+6*B*L=3*e*G^2+f^2*G+3*h*J^2+i^2*J := by
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination r.c4
  have w : 3*B^2+2*a*C=3*e^2*G+e*f^2+3*h^2*J+h*i^2 := by
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination r.c2
  have u := congrArg (fun x : ℤ => (x:F)) q
  have v := congrArg (fun x : ℤ => (x:F)) w
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,show (3:F)=0 by decide,
    show (6:F)=0 by decide,zero_mul,zero_add,add_zero,eq_neg_of_add_eq_zero_left hf,
    eq_neg_of_add_eq_zero_left hG] at u v
  have c0 : (C:F)^2=0 := by linear_combination u
  have eq : (C:F)=0 := by simpa using c0
  have ii : (i:F)^2=0 := by linear_combination -v+2*(a:F)*eq-(i:F)^2*he
  have ih : (i:F)=0 := by simpa using ii
  exact ⟨(md _).mp (by simpa [ih] using hf),(md _).mp ih,
    by have := (md _).mp eq;omega,⟨L,by ring⟩⟩

#print axioms Ray.middle
end Sun
