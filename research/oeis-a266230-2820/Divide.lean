import Middle
namespace Sun
variable {a b c d e f g h i j m k : ℤ}

lemma Ray.divide (r : Ray a b c d e f g h i j m k) (hm : 3 ∣ m) (hn : ¬9 ∣ m) :
    ∃ B C D F' G I J K, k=3*K ∧ Ray a B C D e F' G h I J m K := by
  obtain ⟨hb,_,hk⟩ := r.lower
  obtain ⟨_,he⟩ := origin a e h m r.c0 hm hn
  obtain ⟨B,rfl⟩ := (md _).mp hb
  obtain ⟨K,rfl⟩ := (md _).mp hk
  obtain ⟨⟨V,rfl⟩,⟨I,rfl⟩,⟨C,rfl⟩,⟨D,rfl⟩⟩ := r.middle hm hn
  obtain ⟨⟨G,rfl⟩,⟨J,rfl⟩⟩ := r.inner hm hn
  have p : 2*a*D + 6*B*C = 3*V^3+6*e*V*G+3*I^3+6*h*I*J := by
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination r.c3
  have u := congrArg (fun x : ℤ => (x:F)) p
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,show (3:F)=0 by decide,
    show (6:F)=0 by decide,zero_mul,add_zero] at u
  have hA := (origin a e h m r.c0 hm hn).1
  obtain ⟨T,rfl⟩ := (md D).mp ((mul_eq_zero.mp u).resolve_left
    (mul_ne_zero (by decide) hA))
  have eq : (3*(9*T))^2=(3*G)^3+(3*J)^3 := by convert r.c6 using 1; ring
  have hG := (boost _ _ _ eq).2
  have q : 3*C^2+6*B*T=e*G^2+3*V^2*G+h*J^2+3*I^2*J := by
    apply mul_left_cancel₀ (show (27:ℤ) ≠ 0 by decide)
    linear_combination r.c4
  have v := congrArg (fun x : ℤ => (x:F)) q
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,show (3:F)=0 by decide,
    show (6:F)=0 by decide,zero_mul,add_zero,eq_neg_of_add_eq_zero_left hG] at v
  have jj : (J:F)^2=0 := by linear_combination -v-(J:F)^2*he
  have j0 : (J:F)=0 := by simpa using jj
  have g0 : (G:F)=0 := by simpa [j0] using hG
  obtain ⟨Y,rfl⟩ := (md G).mp g0
  obtain ⟨Z,rfl⟩ := (md J).mp j0
  refine ⟨B,C,T,V,Y,I,Z,K,rfl,r.c0,?_,?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination r.c1
  · apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination r.c2
  · apply mul_left_cancel₀ (show (27:ℤ) ≠ 0 by decide)
    linear_combination r.c3
  · apply mul_left_cancel₀ (show (81:ℤ) ≠ 0 by decide)
    linear_combination r.c4
  · apply mul_left_cancel₀ (show (243:ℤ) ≠ 0 by decide)
    linear_combination r.c5
  · apply mul_left_cancel₀ (show (729:ℤ) ≠ 0 by decide)
    linear_combination r.c6

theorem barrier (r : Ray a b c d e f g h i j m k) (hm : 3 ∣ m) (hn : ¬9 ∣ m) :
    k = 0 := by
  suffices ∀ N : ℕ, ∀ b' c' d' f' g' i' j' k' : ℤ, k'.natAbs = N →
      Ray a b' c' d' e f' g' h i' j' m k' → k'=0 by
    exact this _ _ _ _ _ _ _ _ _ rfl r
  intro N
  induction N using Nat.strong_induction_on with
  | h n ih =>
    intro b' c' d' f' g' i' j' k' kn ray
    by_cases h0 : k'=0
    · exact h0
    obtain ⟨B,C,D,V,G,I,J,K,eq,R⟩ := ray.divide hm hn
    have lt : K.natAbs < n := by omega
    have := ih _ lt _ _ _ _ _ _ _ _ rfl R
    omega

#print axioms barrier
end Sun
