import OMAReductions.R_mo_446398_R1

-- Credit: @vavo

open OMA.S_mo_446398

private theorem mapSm (s : ℂ) (x : V) : D (sm s x) = sm s (D x) := by
  simp [D, sm] <;> ring

private theorem mapLin (s t : ℂ) (x y : V) :
    D (lin s t x y) = lin s t (D x) (D y) := by
  simp [D, lin] <;> constructor <;> ring

private theorem cancelSm (s : ℂ) (x : V) (hs : s ≠ 0)
    (h : sm s x = zeroV) : x = zeroV := by
  cases x
  simpa [sm, zeroV, hs] using h

private theorem eigenZero (x : V) (s : ℂ) (h : D x = sm s x) :
    D x = zeroV := by
  by_cases hs : s = 0
  · rw [h, hs]
    simp [sm, zeroV]
  have hd := (congrArg D h).trans (mapSm s x)
  apply cancelSm s _ hs
  apply cancelSm s _ hs
  rw [← hd, ← mapSm, ← hd]
  simp [D, zeroV]

private theorem selfAnn {x : V} (h : sqZero x) : annihilate x x := by
  unfold sqZero at h
  unfold annihilate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h
  · linear_combination h
  all_goals ring

private theorem swapAnn {x y : V} (hxy : annihilate x y) : annihilate y x := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := hxy
  unfold annihilate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination b
  · linear_combination a
  · linear_combination -c
  · linear_combination -d
  · linear_combination -e
  · linear_combination -f
  · linear_combination -g
  · linear_combination -h

private theorem linAnn {x y z : V} (s t : ℂ) (hx : annihilate x z)
    (hy : annihilate y z) : annihilate (lin s t x y) z := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := hx
  obtain ⟨i,j,k,l,m,n,o,p⟩ := hy
  simp only [annihilate, lin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination s * a + t * i
  · linear_combination s * b + t * j
  · linear_combination s * c + t * k
  · linear_combination s * d + t * l
  · linear_combination s * e + t * m
  · linear_combination s * f + t * n
  · linear_combination s * g + t * o
  · linear_combination s * h + t * p

theorem OMA.solution : OMA.R_mo_446398_R1.H1 := by
  intro x y hf
  constructor
  · rintro ⟨-, ann, hL, hP⟩
    have xl : x ∈ line x := ⟨1, by cases x; simp [sm]⟩
    have xp : x ∈ plane x y := ⟨1, 0, by cases x; simp [lin]⟩
    have yp : y ∈ plane x y := ⟨0, 1, by cases y; simp [lin]⟩
    obtain ⟨q,hq⟩ := hL x xl
    have dx := eigenZero x q hq
    refine ⟨hf, ?_, ?_, ann x xp y yp, dx, ?_⟩
    · simpa [sqZero, pow_two] using (ann x xp x xp).1
    · simpa [sqZero, pow_two] using (ann y yp y yp).1
    obtain ⟨s,t,hy⟩ := hP y yp
    have dy : D (D y) = sm t (D y) := by
      calc
        _ = D (lin s t x y) := congrArg D hy
        _ = _ := by rw [mapLin, dx]; simp [lin, sm, zeroV]
    by_cases ht : t = 0
    · exact ⟨s, by rw [hy, ht]; simp [lin, sm]⟩
    have z := cancelSm t _ ht (dy.symm.trans (eigenZero (D y) t dy))
    exact ⟨0, by rw [z]; simp [zeroV, sm]⟩
  · rintro ⟨-, sx, sy, hxy, dx, k, dy⟩
    refine ⟨⟨x,y,hf,rfl,rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨s,t,rfl⟩ _ ⟨u,v,rfl⟩
      exact linAnn s t (swapAnn (linAnn u v (selfAnn sx) (swapAnn hxy)))
        (swapAnn (linAnn u v hxy (selfAnn sy)))
    · rintro _ ⟨s,rfl⟩
      exact ⟨0, by rw [mapSm, dx]; simp [sm, zeroV]⟩
    · rintro _ ⟨s,t,rfl⟩
      refine ⟨t*k, 0, ?_⟩
      rw [mapLin, dx, dy]
      simp [lin, sm, zeroV, mul_assoc]
