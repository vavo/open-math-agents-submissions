import Boxes
namespace OMA.S_oeis_a035312
open Finset
variable {T : ℕ → ℕ → ℕ} {n x y k l i j K : ℕ}

theorem cell (h : IsZorach T) (u : ∀ i ≤ n, T i 0 ≤ 2^K) (b : k ≤ n) :
    2^k ≤ T n k ∧ T n k ≤ 2^(K+k) := by
  induction k generalizing n with
  | zero => exact ⟨(h n).1.1,u n le_rfl⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have p := ih u (by omega)
      have q := ih (n:=n) (fun i hi => u i (by omega)) (by omega)
      rw [pascal h (by omega),pow_succ,← Nat.add_assoc,pow_succ]
      omega

lemma separate (h : IsZorach T) (u : ∀ i ≤ n, T i 0 ≤ 2^K)
    (small : x < T n 0) (hi : K ≤ k) (kl : k < l) (b : l ≤ n) :
    rowFrom T n x k < rowFrom T n y l := by
  have lo := (cell h (n:=n-1) (k:=k) (fun i hi => u i (by omega)) (by omega)).1
  have r : 2^K ≤ 2^k := Nat.pow_le_pow_right (by decide) hi
  have := u n le_rfl
  have p : rowFrom T n x k < rowFrom T n y (k+1) := by
    rw [rowFrom,shiftTrial,shiftTrial T n y k];omega
  have mono : Monotone (rowFrom T n y) := by
    apply monotone_nat_of_le_succ
    intro i
    change rowFrom T n y i ≤ rowFrom T n y (i+1)
    conv_rhs => rw [rowFrom]
    omega
  exact p.trans_le (mono kl)

theorem compress (h : IsZorach T) (u : ∀ i ≤ n, T i 0 ≤ 2^K) :
    T n 0 ≤ K*n*(2*K) + n*n + 1 := by
  let a := range K ×ˢ range n ×ˢ range (2*K)
  let b := ({K} : Finset ℕ) ×ˢ range n ×ˢ range n
  have size : (a ∪ b).card ≤ K*n*(2*K) + n*n := by
    simpa [a,b,Nat.mul_assoc] using card_union_le a b
  apply le_trans _ (Nat.add_le_add_right size 1)
  apply pack h n (fun p => (min p.1 K,p.2))
  · rintro x hx ⟨k,i,j⟩ ⟨kn,inn,ji,eq⟩
    dsimp at kn inn ji eq ⊢
    by_cases low : k < K
    · have old := (cell h (n:=i) (fun w hw => u w (by omega)) ji).1
      have new := (cell h u kn).2
      rw [(h n).2.2 k kn,shiftTrial] at new
      rw [shiftTrial] at eq
      have lt : j < 2*K := by
        by_contra! no
        have : 2^(K+k) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact mem_union_left _ (by simp [a];omega)
    · exact mem_union_right _ (by simp [b];omega)
  · rintro x hx y hy ⟨k,i,j⟩ ⟨l,r,s⟩ ⟨kn,_,_,eq⟩ ⟨ln,_,_,er⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨clip,rfl,rfl⟩ := e
    dsimp at kn ln eq er
    rcases lt_trichotomy k l with lt|rfl|lt
    · have := separate h (y:=y) u hx (by omega) lt ln
      omega
    · rw [shiftTrial] at eq er;omega
    · have := separate h (y:=x) u hy (by omega) lt kn
      omega
#print axioms compress
end OMA.S_oeis_a035312
