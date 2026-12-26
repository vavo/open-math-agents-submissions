import Blocker
namespace Entry
open Finset

theorem path_three {D : ℕ → Finset ℕ} {s : Finset ℕ} (card : s.card = 3)
    (out : ∀ p ∈ s, ∃ q ∈ s, q ≠ p ∧ q ∈ D p) :
    ∃ x ∈ s, ∃ y ∈ D x, ∃ z ∈ D y, s = {x,y,z} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp card
  have ea := out a (by simp)
  have eb := out b (by simp)
  have ec := out c (by simp)
  simp only [mem_insert,mem_singleton] at ea eb ec
  have ha : b ∈ D a ∨ c ∈ D a := by grind
  have hb : a ∈ D b ∨ c ∈ D b := by grind
  have hc : a ∈ D c ∨ b ∈ D c := by grind
  rcases ha with h|h
  · rcases hb with u|u
    · rcases hc with w|w
      · exact ⟨c,by simp,a,w,b,h,by ext; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]⟩
      · exact ⟨c,by simp,b,w,a,u,by ext; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]⟩
    · exact ⟨a,by simp,b,h,c,u,rfl⟩
  · rcases hc with w|w
    · rcases hb with u|u
      · exact ⟨b,by simp,a,u,c,h,by ext; simp only [mem_insert,mem_singleton,or_left_comm]⟩
      · exact ⟨b,by simp,c,u,a,w,by ext; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]⟩
    · exact ⟨a,by simp,c,h,b,w,by ext; simp only [mem_insert,mem_singleton,or_comm]⟩

theorem count_paths {P : Finset ℕ} {D : ℕ → Finset ℕ} {K : ℕ}
    (deg : ∀ p ∈ P, D p ⊆ P ∧ (D p).card ≤ K)
    (F : Finset (Finset ℕ)) (sub : ∀ s ∈ F, s ⊆ P ∧ s.card = 3 ∧
      ∀ p ∈ s, ∃ q ∈ s, q ≠ p ∧ q ∈ D p) :
    F.card ≤ P.card * (K*K) := by
  let T (x y : ℕ) := (D y).image (fun z => ({x,y,z} : Finset ℕ))
  let U (x : ℕ) := (D x).biUnion (T x)
  have contain : F ⊆ P.biUnion U := by
    intro s hs
    obtain ⟨a,b,c⟩ := sub s hs
    obtain ⟨x,hx,y,hy,z,hz,h⟩ := path_three b c
    exact mem_biUnion.mpr ⟨x,a hx,mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,hz,h.symm⟩⟩⟩
  apply (card_le_card contain).trans
  apply card_biUnion_le.trans
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have dx := deg x hx
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right K dx.2)
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  exact card_image_le.trans (deg y (dx.1 hy)).2
#print axioms count_paths
end Entry
