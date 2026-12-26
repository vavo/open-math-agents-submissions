import System
namespace Sun
variable {a b c d e f g h i j m k : ℤ}

lemma Ray.at_zero (r : Ray a b c d e f g h i j m k) (hm : 3 ∣ m)
    (t : ℤ) (hx : (↑(a+b*t+c*t^2+d*t^3):F)=0)
    (hu : (↑(f+2*g*t):F)+↑(i+2*j*t)=0) : 9 ∣ m := by
  obtain ⟨hb,hc,hk⟩ := r.lower
  have ht : 3 ∣ b+2*c*t+3*d*t^2 := by
    rw [← md]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,hb,hc,show (3:F)=0 by decide]
    ring
  have hv := r.at_point t
  have hx' : 9 ∣ (a+b*t+c*t^2+d*t^3)^2 := by
    obtain ⟨v,eq⟩ := (md _).mp hx
    exact ⟨v^2,by rw [eq];ring⟩
  have hkt := dvd_mul_of_dvd_left ((md _).mp hk) t
  have hyz := addF (e+f*t+g*t^2) (h+i*t+j*t^2) (by omega)
  have vv := cubes _ _ hyz
  have eq := r.slope_at t
  have hy := eq_neg_of_add_eq_zero_left (by rw [← Int.cast_add]; exact (md _).mpr hyz :
    (↑(e+f*t+g*t^2):F)+↑(h+i*t+j*t^2)=0)
  have hq : 3 ∣ (e+f*t+g*t^2)^2*(f+2*g*t)+(h+i*t+j*t^2)^2*(i+2*j*t) := by
    rw [← md,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,hy,
      eq_neg_of_add_eq_zero_left hu]
    ring
  obtain ⟨v,hv'⟩ := hq
  obtain ⟨w,hh⟩ := ht
  obtain ⟨l,hl⟩ := (md _).mp hx
  rw [hh,hl] at eq
  have hkn : 9 ∣ k := ⟨v-2*l*w,by linear_combination eq+3*hv'⟩
  have := dvd_mul_of_dvd_left hkn t
  omega

lemma Ray.high (r : Ray a b c d e f g h i j m k) (hm : 3 ∣ m) (hn : ¬9 ∣ m) :
    (d:F)=0 ∧ (f:F)+i=0 ∧ (g:F)+j=0 := by
  obtain ⟨hb,hc,_⟩ := r.lower
  have u := congrArg (fun x : ℤ => (x:F)) r.c3
  have v := congrArg (fun x : ℤ => (x:F)) r.c6
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,cubeF,hb,hc,
    show (6:F)=0 by decide,zero_mul,mul_zero,add_zero] at u v
  have hd : (d:F)=0 := by
    by_contra h
    apply hn
    apply r.at_zero hm (-a*d)
    · simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_neg,hb,hc,cubeF]
      linear_combination -(a:F)*sqF _ h
    · simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
      linear_combination -u+2*(a:F)*d*v-2*(a:F)*d*sqF _ h
  exact ⟨hd, by simpa [hd] using u.symm, by simpa [hd] using v.symm⟩
#print axioms Ray.high
end Sun
