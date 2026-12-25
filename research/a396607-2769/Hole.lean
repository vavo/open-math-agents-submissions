import Skip

namespace OMA.S_oeis_a396607

def OftenExcept (a : ℕ → ℕ) (q : ℕ) :=
  ∀ L N : ℕ, ∃ n ≥ N, Safe a n {i | bitOffset a n ≤ i ∧
    i ≤ bitOffset a n + L ∧ i ≠ bitOffset a n + q}

def Misses (v q : ℕ) : Prop :=
  q ≠ bitLength v ∧ (q < bitLength v → v.testBit (bitLength v - 1 - q) = false)

lemma eventually_large {a : ℕ → ℕ}
    (gr : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) (v : ℕ) :
    ∃ N, ∀ n ≥ N, v < a n := by
  have at_most_once (i j : ℕ) (h : i < j) : a i ≠ a j :=
    (gr j (by omega)).1.2.1 i h
  have aux (w : ℕ) : ∃ N, ∀ n ≥ N, w ≤ a n := by
    induction w with
    | zero => exact ⟨0,fun n _ => Nat.zero_le _⟩
    | succ w ih =>
      obtain ⟨N,h⟩ := ih
      by_cases occurs : ∃ j, a j = w
      · obtain ⟨j,e⟩ := occurs
        refine ⟨N+j+1,fun n b => ?_⟩
        have := at_most_once j n (by omega)
        have := h n (by omega)
        omega
      · refine ⟨N,fun n b => ?_⟩
        have hh := h n b
        have ne : a n ≠ w := fun e => occurs ⟨n,e⟩
        omega
  exact aux (v+1)

theorem covers {a : ℕ → ℕ}
    (gr : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    {q : ℕ} (often : OftenExcept a q) {v : ℕ} (p : 0 < v) (gap : Misses v q) :
    ∃ j, a j = v := by
  obtain ⟨N,b⟩ := eventually_large gr v
  obtain ⟨n,hn,free⟩ := often (bitLength v) (N+1)
  by_contra absent
  apply Nat.not_le_of_lt (b n (by omega))
  apply (gr n (by omega)).2
  refine ⟨p,fun j _ e => absent ⟨j,e⟩,?_⟩
  have sub (i : ℕ) (hi : (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
      OneAt (bitOffset a n) v i ∨ i = bitOffset a n + bitLength v) :
      (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n ∨
      (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + bitLength v ∧ i ≠ bitOffset a n + q) := by
    rcases hi with f|⟨j,h,e,t⟩|f
    · exact .inl f
    · have ne : j ≠ q := by
        intro he
        subst j
        rw [gap.2 h] at t
        contradiction
      exact .inr (.inr ⟨by omega,by omega,by omega⟩)
    · have := gap.1
      exact .inr (.inr ⟨by omega,by omega,by omega⟩)
  exact fun i hi j hj => free i (sub i hi) j (sub j hj)

def PartialWindow (a : ℕ → ℕ) (n L q : ℕ) :=
  Safe a n {i | bitOffset a n ≤ i ∧ i ≤ bitOffset a n + L ∧ i ≠ bitOffset a n + q}

lemma shorten {a : ℕ → ℕ} {n L q K : ℕ}
    (h : PartialWindow a n L q) (b : K ≤ L) : PartialWindow a n K q := by
  intro i hi j hj
  have sub (t : ℕ) (ht : (∃ u < n, OneAt (bitOffset a u) (a u) t) ∨
      t = bitOffset a n ∨ (bitOffset a n ≤ t ∧ t ≤ bitOffset a n+K ∧ t ≠ bitOffset a n+q)) :
      (∃ u < n, OneAt (bitOffset a u) (a u) t) ∨
      t = bitOffset a n ∨ (bitOffset a n ≤ t ∧ t ≤ bitOffset a n+L ∧ t ≠ bitOffset a n+q) := by
    rcases ht with f|f|⟨x,y,z⟩
    · exact .inl f
    · exact .inr (.inl f)
    · exact .inr (.inr ⟨x,by omega,z⟩)
  exact h i (sub i hi) j (sub j hj)

theorem fixed_hole {a : ℕ → ℕ} {k : ℕ}
    (many : ∀ L N : ℕ, ∃ q, 1 ≤ q ∧ q ≤ k ∧ ∃ n ≥ N, PartialWindow a n L q) :
    ∃ q, 1 ≤ q ∧ q ≤ k ∧ OftenExcept a q := by
  induction k with
  | zero =>
    obtain ⟨q,u,v,_⟩ := many 0 0
    omega
  | succ k ih =>
    by_cases yes : OftenExcept a (k+1)
    · exact ⟨_,Nat.succ_pos _,Nat.le_refl _,yes⟩
    unfold OftenExcept at yes
    push Not at yes
    obtain ⟨l,m,fail⟩ := yes
    obtain ⟨q,hq,le,o⟩ := ih (by
      intro L N
      obtain ⟨q,hq,b,n,p,w⟩ := many (l+L) (m+N)
      have ne : q ≠ k+1 := by
        intro e
        subst q
        exact fail n (by omega) (shorten w (by omega : l ≤ l+L))
      exact ⟨q,hq,by omega,n,by omega,shorten w (by omega)⟩)
    exact ⟨q,hq,by omega,o⟩

theorem low_half {a : ℕ → ℕ}
    (gr : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    {q : ℕ} (often : OftenExcept a q) (hq : 1 ≤ q)
    (e : ℕ) (he : q ≤ e) (x : ℕ) (hx : x < 2^(e-q)) :
    ∃ j, a j = 2^e+x := by
  have bl := (low_bits (Nat.sub_le e q) hx).1
  apply covers gr often (Nat.add_pos_left (Nat.two_pow_pos _) _)
  refine ⟨by omega, fun _ => ?_⟩
  rw [bl, Nat.testBit_two_pow_add_gt (by omega : e+1-1-q < e),
     Nat.testBit_eq_decide_div_mod_eq, show e+1-1-q = e-q by omega, Nat.div_eq_of_lt hx]
  rfl

#print axioms covers
#print axioms fixed_hole
#print axioms low_half
end OMA.S_oeis_a396607
