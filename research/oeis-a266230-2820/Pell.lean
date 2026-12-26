import Obstruction
import Mod
namespace Sun

lemma squareInt (x : ℚ) (n : ℤ) (h : x^2 = n) : ∃ u : ℤ, u^2 = n := by
  have e : (x.num : ℚ) ^ 2 = (n : ℚ) * (x.den : ℚ)^2 := by
    rw [← div_eq_iff (by positivity : (x.den : ℚ)^2 ≠ 0), ← div_pow, x.num_div_den,h]
  have ee : x.num^2 = n * (x.den : ℤ)^2 := by exact_mod_cast e
  have dv : x.den ∣ x.num.natAbs^2 := by
    have a := Int.natAbs_dvd_natAbs.mpr
      (show (x.den : ℤ) ∣ x.num^2 from ⟨n*x.den, by rw [ee];ring⟩)
    simpa [Int.natAbs_pow] using a
  have hd := (x.reduced.pow_left 2).symm.eq_one_of_dvd dv
  exact ⟨x.num,by simpa [hd] using ee⟩

lemma noPell (m s w k u : ℤ) (hm : m % 9 = 4)
    (h : 3*k^2*(w^2+k^2) = (2*k^3-4*m)*(s+2*k))
    (hu : u^2 = k^2*s-4*m) : False := by
  have a := congrArg (fun x : ℤ => (x : F)) h
  have b := congrArg (fun x : ℤ => (x : F)) hu
  have m1 : (m : F) = 1 := by
    have t := (md (m-1)).mpr (by omega)
    simpa [sub_eq_zero] using t
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,m1,
    show (3 : F)=0 from by decide,zero_mul] at a b
  have nk : (k : F) ≠ 0 := by
    intro hk
    rw [hk] at b
    exact (show ∀ z : F, z^2 ≠ 0^2*s-4*1 by
      simp only [zero_pow (by decide : 2 ≠ 0),zero_mul]
      decide) u b
  have ks : (k : F)^2=1 := sqF _ nk
  have kdiv : 3 ∣ k^2-1 := (md _).mp (by simp [ks])
  obtain ⟨r,hr⟩ := kdiv
  have dc : 9 ∣ k^6-1 := ⟨3*r^3+3*r^2+r,by
    rw [show k^6=(k^2)^3 by ring,show k^2=3*r+1 by omega];ring⟩
  have dm : 9 ∣ m^2-16 := by
    have d : 9 ∣ m-4 := by omega
    rw [show m^2-16=(m-4)*(m+4) by ring]
    exact dvd_mul_of_dvd_left d _
  have h3 : (k : F) = 2 ∨ (u : F) = 0 := by
    rw [cubeF] at a
    rw [ks,one_mul] at b
    rw [← show (u : F)^2+4*1=s by rw [b];ring] at a
    exact (show ∀ x z : F, 0=(2*x-4*1)*(z^2+4*1+2*x) → x=2 ∨ z=0 by decide) k u a
  have du : 9 ∣ (2*k^3-4*m)*u^2 := by
    rcases h3 with hk|hu'
    · obtain ⟨j,hj⟩ := (md (k+1)).mp (by simp [hk];decide)
      have e : 9 ∣ k^3+1 := ⟨3*j^3-3*j^2+j,by rw [show k=3*j-1 by omega];ring⟩
      exact dvd_mul_of_dvd_left (show 9 ∣ 2*k^3-4*m by omega) _
    · obtain ⟨j,hj⟩ := (md u).mp hu'
      exact dvd_mul_of_dvd_right (show 9 ∣ u^2 from ⟨j^2,by rw [hj];ring⟩) _
  have e : 3*(k^4*(w^2+k^2)) = 4*k^6-16*m^2+(2*k^3-4*m)*u^2 := by
    linear_combination k^2*h - (2*k^3-4*m)*hu
  have t : 3 ∣ k^4*(w^2+k^2) := by omega
  rw [← md] at t
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,show (k : F)^4=1 by
    rw [show (k : F)^4=(k^2 : F)^2 by ring, ks,one_pow],ks,one_mul] at t
  exact (show ∀ x : F, x^2+1 ≠ 0 by decide) w t

theorem pell_gap (m s w : ℤ) (a t q : ℚ)
    (hs : (s : ℚ) = t^2 + q)
    (hm : 4*(m : ℚ) = q*a^2)
    (hw : 3*(w : ℚ)^2 = (2*a-q)*t^2 + a^2-q^2) : m % 9 ≠ 4 := by
  obtain ⟨k,rfl⟩ := parameter m s w a t q hs hm hw
  obtain ⟨u,hu⟩ := squareInt (k*t) (k^2*s-4*m) (by
    push_cast
    linear_combination -(k : ℚ)^2*hs + hm)
  exact fun he => noPell m s w k u he (restrict m s w k t q hs hm hw) hu

#print axioms pell_gap
end Sun
