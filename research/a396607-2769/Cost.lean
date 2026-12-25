import Straight
namespace OMA.S_oeis_a396607

def specimen (K q w x : ℕ) :=
  Nat.ofBits (n:=K+1+w) fun i =>
    if i.val < w then x.testBit i.val else decide (i.val+q ≠ K+w)

lemma specimen_len {K q w x : ℕ} (hp : 0 < q) :
    0 < specimen K q w x ∧ bitLength (specimen K q w x) = K+1+w := by
  have top : (specimen K q w x).testBit (K+w) = true := by
    unfold specimen
    rw [Nat.testBit_ofBits_lt _ _ (by omega),if_neg (by simp)]
    simp
    omega
  have b : 2^(K+w) ≤ specimen K q w x := by
    by_contra h
    rw [Nat.testBit_lt_two_pow (by omega)] at top
    contradiction
  have z := Nat.two_pow_pos (K+w)
  have nz : specimen K q w x ≠ 0 := by omega
  have l := (Nat.le_log2 nz).mpr b
  have u : (specimen K q w x).log2 < K+1+w :=
    (Nat.log2_lt nz).mpr (Nat.ofBits_lt_two_pow _)
  unfold bitLength
  omega

lemma specimen_prefix {K q w x i : ℕ} (hp : 0 < q) (hi : i ≤ K) :
    (specimen K q w x).testBit (bitLength (specimen K q w x)-1-i) = decide (i ≠ q) := by
  rw [(specimen_len hp).2]
  unfold specimen
  rw [Nat.testBit_ofBits_lt _ _ (by omega),if_neg (by simp;omega)]
  simp only
  congr 1
  apply propext
  omega

lemma specimen_inj {K q w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w)
    (e : specimen K q w x = specimen K q w y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b : i < w
  · have r := congrArg (fun t : ℕ => t.testBit i) e
    simp [specimen,Nat.testBit_ofBits_lt _ i (by omega : i < K+1+w),b] at r
    exact r
  · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx p),Nat.testBit_lt_two_pow (lt_of_lt_of_le hy p)]

lemma earlier {a : ℕ → ℕ} {n q K w x : ℕ}
    (g : IsLeast {v | Eligible a n v} (a n))
    (hp : 0 < q) (hq : q ≤ K)
    (h : PartialWindow a n (K+1+w) q) (over : K+1+w < bitLength (a n)) :
    ∃ j < n, a j = specimen K q w x := by
  let v := specimen K q w x
  obtain ⟨p,bl⟩ := specimen_len (K:=K) (w:=w) (x:=x) hp
  by_contra old
  have small : v < a n := by
    have pos : 0 < a n := g.1.1
    have f : v.log2 < (a n).log2 := by unfold bitLength at bl over;unfold v;omega
    exact Nat.lt_of_lt_of_le ((Nat.log2_lt (by exact Nat.ne_of_gt p)).mp f)
      ((Nat.le_log2 (by omega : a n ≠ 0)).mp (Nat.le_refl _))
  apply Nat.not_le_of_lt small
  apply g.2
  refine ⟨p,fun j y z => old ⟨j,y,z⟩,?_⟩
  have sub (i : ℕ) (hi : (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
      OneAt (bitOffset a n) v i ∨ i = bitOffset a n + bitLength v) :
      (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n ∨
      (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + (K+1+w) ∧ i ≠ bitOffset a n + q) := by
    unfold v at hi
    rcases hi with o|⟨j,b,e,t⟩|e
    · exact .inl o
    · have ne : j ≠ q := by
        intro he
        subst j
        rw [specimen_prefix hp hq] at t
        simp at t
      exact .inr (.inr ⟨by omega,by omega,by omega⟩)
    · exact .inr (.inr ⟨by omega,by omega,by omega⟩)
  exact fun i hi j hj => h i (sub i hi) j (sub j hj)

lemma specimen_ok {a : ℕ → ℕ} {j K q w x : ℕ}
    (g : Eligible a j (a j)) (p : 0 < q) (eq : a j = specimen K q w x) :
    PartialWindow a j K q := by
  have sub (i : ℕ) (hi : (∃ u < j, OneAt (bitOffset a u) (a u) i) ∨ i = bitOffset a j ∨
      (bitOffset a j ≤ i ∧ i ≤ bitOffset a j + K ∧ i ≠ bitOffset a j + q)) :
      (∃ u < j, OneAt (bitOffset a u) (a u) i) ∨
      OneAt (bitOffset a j) (a j) i ∨ i = bitOffset a j + bitLength (a j) := by
    rcases hi with old|start|⟨low,high,ne⟩
    · exact .inl old
    · exact .inr (.inl (start.symm ▸ starts g.1 _))
    · right;left
      rw [eq]
      refine ⟨i-bitOffset a j,?_,by omega,?_⟩
      · rw [(specimen_len p).2]
        omega
      · rw [specimen_prefix p (by omega)]
        exact decide_eq_true (by omega)
  exact fun i hi t ht => g.2.2 i (sub i hi) t (sub t ht)

theorem corner_count {a : ℕ → ℕ} {n q K w : ℕ}
    (gr : ∀ i, 0 < i → IsLeast {v | Eligible a i v} (a i)) (hn : 0 < n)
    (lo : 2 ≤ q) (hi : q+2 ≤ K)
    (h : PartialWindow a n (K+1+w) q) (over : K+1+w < bitLength (a n))
    (exceptional : Finset ℕ)
    (outside : ∀ j < n, j ∉ exceptional → 0 < j ∧ Straight (bitOffset a j) K ∧
      ¬ Safe a j (window (bitOffset a j) 0 K)) :
    2^w ≤ exceptional.card := by
  have many (x : Fin (2^w)) : ∃ j : exceptional, a j = specimen K q w x.val := by
    obtain ⟨j,b,eq⟩ := earlier (x:=x.val) (gr n hn) (by omega : 0 < q) (by omega) h over
    have mem : j ∈ exceptional := by
      by_contra no
      obtain ⟨pj,line,blocked⟩ := outside j b no
      exact blocked (fill_hole lo hi line (specimen_ok (gr j pj).1 (by omega) eq))
    exact ⟨⟨j,mem⟩,eq⟩
  choose f hf using many
  have inj : Function.Injective f := by
    intro x y hxy
    have eq := hf x
    rw [hxy,hf y] at eq
    exact Fin.ext (specimen_inj x.isLt y.isLt eq.symm)
  simpa using Fintype.card_le_of_injective f inj

#print axioms corner_count
end OMA.S_oeis_a396607
