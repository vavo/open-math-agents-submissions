import Mixed
namespace Walk
open OMA.S_oeis_a352920
theorem earlier {j x : ℕ} (hs : x &&& b j = x) : ∃ k ≤ j, b k = x := by
  by_cases hx : x = 0
  · exact ⟨0,Nat.zero_le _,origin.trans hx.symm⟩
  cases j with
  | zero => simp [origin] at hs; exact False.elim (hx hs.symm)
  | succ j =>
    obtain ⟨k,hk,he⟩ := occurred (down (here j) (Nat.pos_of_ne_zero hx) hs)
    exact ⟨k+1,by omega,he⟩

theorem nextStrict {i j : ℕ} (sub : b i &&& b j = b i) (ne : i ≠ j) :
    i < j ∧ b (i+1) < b (j+1) := by
  obtain ⟨t,ht,he⟩ := earlier sub
  have eq := unique he
  have lt : i < j := by omega
  refine ⟨lt,lt_of_le_of_ne ?_ (fun e => ne (Nat.succ.inj (unique e)))⟩
  have pos := bp (Nat.zero_lt_succ j)
  cases i with
  | zero => rw [one]; exact pos
  | succ i =>
    have h : b (j+1) &&& b (i+1) = 0 := by
      rw [Nat.and_comm,←sub,Nat.and_assoc,dis,Nat.and_zero]
    apply least pos _ h
    intro hx
    obtain ⟨u,hu,e⟩ := occurred hx
    have := unique e
    omega

theorem noMatch {i j : ℕ} (cover : b i ||| b (i+1) = b j ||| b (j+1))
    (sub : b i &&& b j = b i) : i = j := by
  by_contra ne
  have l := (nextStrict sub ne).2
  have h : b (j+1) &&& b (i+1) = b (j+1) := by
    have e : b (j+1) &&& b i = 0 := by
      rw [Nat.and_comm,←sub,Nat.and_assoc,dis,Nat.and_zero]
    have v := congrArg (fun x : ℕ => b (j+1) &&& x) cover
    simpa only [Nat.and_or_distrib_left,e,Nat.zero_or,Nat.and_self,
      show b (j+1) &&& b j = 0 by rw [Nat.and_comm,dis]] using v
  exact (not_le.mpr l) (h.ge.trans Nat.and_le_right)
end Walk
#print axioms Walk.nextStrict
#print axioms Walk.noMatch
