import Cute
namespace Cute
variable {A B C D : Type*}
def Changes (f : A → B → ℤ) := ∃ a b a' b', f a b ≠ f a' b'

lemma rectangle {x y u v r s t w : ℤ} (e : x*u+1=r*t) (f : y*u+1=s*t)
    (g : x*v+1=r*w) (h : y*v+1=s*w) : x=y ∨ u=v := by
  apply (or_congr sub_eq_zero sub_eq_zero).mp
  apply mul_eq_zero.mp
  linear_combination (y*v+1)*e - (x*v+1)*f - (s*t)*g + (r*t)*h

lemma leftOnly (F : A → B → ℤ) (G : C → D → ℤ) (H : A → C → ℤ) (K : B → D → ℤ)
    (he : ∀ a b c d, F a b * G c d + 1 = H a c * K b d)
    (hf : ∃ a a' b, F a b ≠ F a' b) (hg : Changes G) (hh : Changes H) :
    ¬ Changes K := by
  obtain ⟨a,a',b,ha⟩ := hf
  have cd (c d d') : G c d = G c d' :=
    (rectangle (he a b c d) (he a' b c d) (he a b c d') (he a' b c d')).resolve_left ha
  obtain ⟨c,d,c',d',hc⟩ := hg
  rw [cd c' d' d] at hc
  have he' (i j u v) := (he i j u v).trans (mul_comm _ _)
  have ab (i j j') : F i j = F i j' :=
    (rectangle (he' i j c d) (he' i j' c d) (he' i j c' d) (he' i j' c' d)).resolve_right hc
  obtain ⟨i,j,hn⟩ : ∃ i j, H i j ≠ 0 := by
    obtain ⟨i,j,i',j',he'⟩ := hh
    by_cases h : H i j = 0
    · exact ⟨i',j',fun h' => he' (h.trans h'.symm)⟩
    exact ⟨i,j,h⟩
  rintro ⟨m,n,m',n',hm⟩
  apply hm
  apply mul_left_cancel₀ hn
  rw [← he,← he,ab i m m',cd j n n']

/-- Two successive products cannot both split across (possibly different)
partitions of a common parameter grid, with all four factors nonconstant. -/
theorem independent (F : A → B → ℤ) (G : C → D → ℤ) (H : A → C → ℤ) (K : B → D → ℤ)
    (he : ∀ a b c d, F a b * G c d + 1 = H a c * K b d)
    (hf : Changes F) (hg : Changes G) (hh : Changes H) (hk : Changes K) : False := by
  obtain ⟨a,b,a',b',h⟩ := hf
  by_cases h' : F a b = F a' b
  · have gg : Changes (fun d c => G c d) := by
      obtain ⟨c,d,c',d',h⟩ := hg
      exact ⟨d,c,d',c',h⟩
    exact leftOnly (fun b a => F a b) (fun d c => G c d) K H
      (fun b a d c => (he a b c d).trans (mul_comm _ _))
      ⟨b,b',a',fun hb => h (h'.trans hb)⟩ gg hk hh
  exact leftOnly F G H K he ⟨a,a',b,h'⟩ hg hh hk

#print axioms independent
end Cute
