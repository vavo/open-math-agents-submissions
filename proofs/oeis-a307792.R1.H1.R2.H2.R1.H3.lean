import OMAReductions.R_oeis_a307792_R1_H1_R2_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H2_R1.H3 := by
  unfold OMA.R_oeis_a307792_R1_H1_R2_H2_R1.H3
  intro words k n t h1 ho hf ht hp
  have word (l : List ℕ) (hl : ∀ x ∈ l, x ∈ ({1,3,7,9} : Finset ℕ)) :
      l ∈ words l.length := by
    induction l with
    | nil => exact Finset.mem_singleton_self _
    | cons a l ih =>
      exact Finset.mem_image.mpr ⟨(a,l), Finset.mem_product.mpr
        ⟨hl a (by simp), ih fun x hx => hl x (by simp [hx])⟩, rfl⟩
  let w := (Nat.digits 10 (t/10)).take k
  have dig := Nat.digits_eq_cons_digits_div (b:=10) (n:=t) (by decide) (by omega)
  rw [h1] at dig
  have len := (Nat.lt_digits_length_iff (b:=10) (k:=k) (by decide) t).mpr ht
  rw [dig, List.length_cons] at len
  have lw : w.length = k := by unfold w; rw [List.length_take, min_eq_left (by omega)]
  have split : (1 :: w) ++ (Nat.digits 10 t).drop (k+1) = Nat.digits 10 t := by
    rw [dig]
    simp [w]
  have mem (x : ℕ) (hx : x ∈ 1 :: w) : x ∈ Nat.digits 10 t := by
    rw [← split]
    exact List.mem_append_left _ hx
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [← lw]
    apply word
    intro x hx
    have h := mem x (List.mem_cons_of_mem _ hx)
    have bound := Nat.digits_lt_base (by decide) h
    have dv : x ∣ n := hp ▸ List.dvd_prod h
    have h2 : ¬ 2 ∣ x := fun e => (show ¬ 2 ∣ n by omega) (e.trans dv)
    have h5 : ¬ 5 ∣ x := fun e => hf (e.trans dv)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have e := congrArg (Nat.ofDigits 10) split
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, List.length_cons, lw] at e
    have small := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=1::w) (by decide)
      (fun x hx => Nat.digits_lt_base (by decide) (mem x hx))
    rw [List.length_cons, lw] at small
    exact (congrArg (· % 10^(k+1)) e.symm).trans (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small])
  · rw [← split, List.prod_append, List.prod_cons, one_mul] at hp
    exact hp
