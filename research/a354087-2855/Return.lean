import Bridge
open OMA.S_oeis_a354087 OMA.R_oeis_a354087_R2
namespace Rise

/-- Only the first vertex must be composite. There is no size comparison
between the first and second values. Return means a second smooth value. -/
def Returns (b : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, (∀ i j, i < j → u i ≠ u j ∧ (1 < (u j).gcd (u i) → u j &&& u i = 1 → u (i+1) ≤ u j)) →
    (∀ i, 1 < u i ∧ u i % 2 = 1 ∧ Beats (u i) (u (i+1)) ∧
      1 < (u (i+1)).gcd (u i) ∧ u (i+1) &&& u i = 1) →
    ¬ Rougher b (u 0) → ¬ (u 0).Prime → b < 2^(u 0).log2 →
    (∀ q : ℕ, q.Prime → q ∣ u 1 → b < q → q < 2^(u 0).log2) →
    ∃ i > 0, ¬ Rougher b (u i)

theorem priority {i j : ℕ} (h : i < j) : val i ≠ val j ∧
    (1 < (val j).gcd (val i) → val j &&& val i = 1 → val (i+1) ≤ val j) := by
  cases j with
  | zero => omega
  | succ j =>
    let pool := fun t => {k : ℕ | 0 < k ∧ k ∉ terms t ∧ 1 < k.gcd (val t) ∧
      Rise.popcount (k &&& val t) = 1}
    have ne : (pool j).Nonempty := by
      by_contra empty
      have le : 1 < sInf (pool j) := heads (j+1)
      rw [Set.not_nonempty_iff_eq_empty.mp empty] at le
      simp at le
    have fresh : val (j+1) ∉ terms j := (Nat.sInf_mem ne).2.1
    have extend (v) (ij : i ≤ j) (m : v ∈ terms i) : v ∈ terms j := by
      clear h ne fresh
      induction ij with
      | refl => exact m
      | step _ ih => exact List.mem_cons_of_mem _ ih
    have unused : val (j+1) ∉ terms i := fun m => fresh (extend _ (by omega) m)
    constructor
    · intro eq
      rw [← eq] at unused
      exact unused (by cases i <;> simp [val,terms])
    · intro g b
      have mem : val (j+1) ∈ pool i := ⟨Nat.zero_lt_one.trans (heads _),unused,g,by
        rw [b]; decide⟩
      exact Nat.sInf_le mem

theorem sufficient (assumeReturn : ∀ k, ∃ b ≥ k, Returns b) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  apply finish_by_evens
  by_contra! stop
  obtain ⟨B,hB⟩ := stop
  have tail : ∀ j ≥ B, Odd (val j) := fun j hj =>
    Nat.not_even_iff_odd.mp (fun e => hB j hj e.two_dvd)
  obtain ⟨K,best⟩ := before_evens tail
  let u := fun i => val (B+K+i)
  have good (i : ℕ) : 1 < u i ∧ u i % 2 = 1 ∧ Beats (u i) (u (i+1)) ∧
      1 < (u (i+1)).gcd (u i) := by
    refine ⟨heads _, Nat.odd_iff.mp (tail _ (by omega)), ?_, ?_⟩
    · intro e lt pos even gt one
      have small := best (B+K+i) (by omega) e pos even gt one
      exact lt.asymm small
    · rw [Nat.gcd_comm]
      exact common_large _
  have go (b) : ∃ N, ∀ i ≥ N, Rougher b (u i) := by
    obtain ⟨N,h⟩ := grows tail b
    exact ⟨N,fun i hi => h (B+K+i) (by omega)⟩
  obtain ⟨b,hb,hit⟩ := assumeReturn (u 0)
  obtain ⟨j,old,comp,room,cap,late⟩ := boundary u good go b hb
  let v := fun i => u (j+i)
  have first : ∀ i k, i < k → v i ≠ v k ∧
      (1 < (v k).gcd (v i) → v k &&& v i = 1 → v (i+1) ≤ v k) :=
    fun i k lt => priority (show B+K+(j+i) < B+K+(j+k) by omega)
  have steps (i) : 1 < v i ∧ v i % 2 = 1 ∧ Beats (v i) (v (i+1)) ∧
      1 < (v (i+1)).gcd (v i) ∧ v (i+1) &&& v i = 1 := by
    obtain ⟨gt,odd,step,f⟩ := good (j+i)
    refine ⟨gt,odd,step,f,?_⟩
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and]
    by_cases zero : t = 0
    · subst t
      have a1 : v (i+1) % 2 = 1 := (good (j+i+1)).2.1
      have a0 : v i % 2 = 1 := odd
      simp [a1,a0]
    · have hole : ¬ ((v i).testBit t = true ∧ (v (i+1)).testBit t = true) :=
        no_shared_high (tail (B+K+(j+i)) (by omega)) (tail _ (by omega)) (by omega)
      have low : 1 < 2^t := Nat.one_lt_two_pow zero
      rw [Nat.testBit_lt_two_pow low]
      exact Bool.eq_false_iff.mpr fun b => hole (Bool.and_eq_true_iff.mp b).symm
  obtain ⟨i,hi,back⟩ := hit v first steps old comp room cap
  exact back (late _ (Nat.lt_add_of_pos_right hi))

#print axioms sufficient
end Rise
