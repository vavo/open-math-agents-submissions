import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
-- Extends the parity decomposition of upstream reduction oeis-a166051.R2.
namespace JacobiPrefix
open Finset

private abbrev χ (k i : ℕ) := jacobiSym (i : ℤ) k
private abbrev S (k u : ℕ) := ∑ i ∈ Icc 1 u, χ k i

private lemma reflect {k i : ℕ} (h : k % 4 = 1) (hi : i ≤ k) :
    χ k (k-i) = χ k i := by
  have hm : (↑(k-i) : ℤ) % (k : ℤ) = (-(i : ℤ)) % (k : ℤ) := by
    rw [Nat.cast_sub hi, sub_eq_neg_add, Int.add_emod_right]
  rw [χ, χ, jacobiSym.mod_left' hm, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four h, one_mul]

private lemma symbol_two {k : ℕ} (h : k % 8 = 5) : jacobiSym 2 k = -1 := by
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, h, Nat.odd_iff.mp ho]
  norm_num

private lemma double_neg {k i : ℕ} (h : k % 8 = 5) : χ k (2*i) = -χ k i := by
  change jacobiSym (↑(2*i) : ℤ) k = -jacobiSym (i : ℤ) k
  rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, symbol_two h, neg_one_mul]

lemma fold_identity {k m : ℕ} (hk : k % 8 = 5) (hm : m ≤ k/2) :
    S k ((k-1-m)/2) = S k m + S k (m/2) + S k (k/2) := by
  let A := Icc 1 (m/2)
  let B := Icc ((k-1-m)/2+1) (k/2)
  have sets : Icc 1 m = A.image (2*·) ∪ B.image (fun j => k-2*j) := by
    ext i
    simp only [A, B, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hi, hj⟩
      by_cases he : i % 2 = 0
      · exact Or.inl ⟨i/2, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨(k-i)/2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, ⟨_,_⟩,rfl⟩ | ⟨j, ⟨_,_⟩,rfl⟩) <;> constructor <;> omega
  have disj : Disjoint (A.image (2*·)) (B.image (fun j => k-2*j)) := by
    rw [Finset.disjoint_left]
    intro i ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    have := (mem_Icc.mp hy).2
    omega
  have sb : ∑ j ∈ B, χ k j = S k (k/2) - S k ((k-1-m)/2) := by
    have union : Icc 1 (k/2) = Icc 1 ((k-1-m)/2) ∪ B := by
      ext j
      simp only [B, mem_Icc, mem_union]
      omega
    have dj : Disjoint (Icc 1 ((k-1-m)/2)) B := by
      rw [disjoint_left]
      intro j hj hj'
      have := (mem_Icc.mp hj).2
      have := (mem_Icc.mp hj').1
      omega
    unfold S
    rw [union, sum_union dj]
    omega
  have eq : S k m = -S k (m/2) - ∑ j ∈ B, χ k j := by
    change (∑ i ∈ Icc 1 m, χ k i) = _
    rw [sets, sum_union disj, sum_image, sum_image]
    · have refl : ∀ j ∈ B, χ k (k-2*j) = -χ k j := by
        intro j hj
        have := (mem_Icc.mp hj).2
        rw [reflect (by omega) (by omega), double_neg hk]
      simp_rw [double_neg hk]
      rw [sum_congr rfl refl, sum_neg_distrib, sum_neg_distrib]
      rfl
    · intro x hx y hy he
      have xb : x ≤ k/2 := (mem_Icc.mp hx).2
      have yb : y ≤ k/2 := (mem_Icc.mp hy).2
      change k-2*x = k-2*y at he
      omega
    · intro x _ y _ he
      change 2*x = 2*y at he
      omega
  rw [sb] at eq
  omega
-- The preceding fold is from @vavo, desk #2443285 and subsequent work based on R2. The next sum lemma is from R2.
private lemma sum_next (k u : ℕ) : S k (u+1) = S k u + χ k (u+1) := by
  have eq : Icc 1 (u+1) = insert (u+1) (Icc 1 u) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  unfold S
  rw [eq,sum_insert (by simp), add_comm]

lemma sixth_mul_three {m : ℕ} (r : m%8=7) :
    S (3*m) (m/2) + S (3*m) (3*m/2) = 0 := by
  have h := fold_identity (show 3*m%8=5 by omega) (show m≤3*m/2 by omega)
  have g := fold_identity (show 3*m%8=5 by omega) (show m-1≤3*m/2 by omega)
  rw [show (3*m-1-m)/2=m-1 by omega] at h
  rw [show (3*m-1-(m-1))/2=m by omega,show (m-1)/2=m/2 by omega] at g
  omega

lemma last {m : ℕ} (r : m%8=7) (v : m%3=2) : χ (3*m) (m/2) = 1 := by
  have h := double_neg (i:=m/2) (show 3*m%8=5 by omega)
  have u : χ (3*m) (2*(m/2)) = -1 := by
    unfold χ
    rw [jacobiSym.mul_right' _ (by decide : 3≠0) (show m≠0 by omega)]
    have a : ((↑(2*(m/2)) : ℤ) % 3) = (1:ℤ)%3 := by omega
    have b : ((↑(2*(m/2)) : ℤ) % (m:ℤ)) = (-1:ℤ)%(m:ℤ) := by
      rw [show (↑(2*(m/2)) : ℤ) = -1 + m by omega, Int.add_emod_right]
    have w : (↑(2*(m/2)) : ℤ) % ((3:ℕ):ℤ) = (1:ℤ)%((3:ℕ):ℤ) := by simpa using a
    rw [jacobiSym.mod_left' w,jacobiSym.one_left,jacobiSym.mod_left' b,
      jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four (by omega),one_mul]
  omega

theorem negative69 {k : ℕ} (hk : k%72=69) :
    ∃ u : ℕ, 1≤u ∧ u≤(k-1)/2 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k < 0 := by
  obtain ⟨m,hm⟩ : ∃ m, k=3*m := ⟨k/3,by omega⟩
  subst k
  have a := sixth_mul_three (show m%8=7 by omega)
  have b := last (show m%8=7 by omega) (by omega)
  have c := sum_next (3*m) (m/2-1)
  rw [show m/2-1+1=m/2 by omega] at c
  by_cases h : S (3*m) (3*m/2) < 0
  · exact ⟨3*m/2,by omega,by omega,h⟩
  exact ⟨m/2-1,by omega,by omega,show S (3*m) (m/2-1)<0 by omega⟩

#print axioms negative69
end JacobiPrefix
