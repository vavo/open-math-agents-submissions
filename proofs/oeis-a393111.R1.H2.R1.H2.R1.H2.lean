import OMAReductions.R_oeis_a393111_R1_H2_R1_H2_R1

-- Credit: @vavo

private lemma uniqueBlock (a b : List ℕ) (hl : a.length = b.length)
    (ha : ∀ x ∈ a, x < 10) (hb : ∀ x ∈ b, x < 10)
    (h : Nat.ofDigits 10 a = Nat.ofDigits 10 b) : a = b := by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.forall_mem_cons] at ha hb
      rw [Nat.ofDigits_cons, Nat.ofDigits_cons] at h
      have hxy : x = y := by omega
      rw [hxy, ih ys (by simpa using hl) ha.2 hb.2 (by omega)]

private lemma splitBlock (n i : ℕ) (hi : i ≤ (Nat.digits 10 n).length) :
    n % 10^i = Nat.ofDigits 10 ((Nat.digits 10 n).take i) ∧
    n / 10^i = Nat.ofDigits 10 ((Nat.digits 10 n).drop i) := by
  have h := Nat.ofDigits_append (b := 10)
    (l1 := (Nat.digits 10 n).take i) (l2 := (Nat.digits 10 n).drop i)
  have b := Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 10 n).take i)
    (by decide : 1 < 10) (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx))
  rw [List.take_append_drop, Nat.ofDigits_digits] at h
  rw [List.length_take, min_eq_left hi] at h b
  constructor
  · conv => lhs; rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
  · conv => lhs; rw [h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt b, zero_add]

theorem OMA.solution : OMA.R_oeis_a393111_R1_H2_R1_H2_R1.H2 := by
  intro n L t ht htL hlo hhi hp
  have len : (Nat.digits 10 n).length = L := by
    have h := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr hlo
    have h' : ¬ L < (Nat.digits 10 n).length := by
      rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
      omega
    omega
  let a := (Nat.digits 10 n).take t
  have ha : ∀ x ∈ a.reverse, x < 10 := fun x hx =>
    Nat.digits_lt_base (by decide) (List.mem_of_mem_take (List.mem_reverse.mp hx))
  have la : a.reverse.length = t := by simp [a, len, min_eq_left htL]
  have hi : n / 10^(L-t) = Nat.ofDigits 10 a.reverse := by
    unfold a
    rw [List.reverse_take, hp.reverse_eq, len]
    exact (splitBlock n _ (by omega)).2
  rw [hi, (splitBlock n t (by omega)).1]
  change (_ → Nat.ofDigits 10 a = _) ∧ (_ → Nat.ofDigits 10 a = _)
  constructor
  · intro h
    have z (k : ℕ) : Nat.ofDigits 10 (List.replicate k 0) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    have eq := uniqueBlock a.reverse (List.replicate (t-1) 0 ++ [1])
      (by rw [la]; simp; omega) ha (by simp; intro x hx; omega) (by rw [Nat.ofDigits_append, z, List.length_replicate, h]; simp)
    have e := congrArg List.reverse eq
    simp at e
    rw [e, Nat.ofDigits_cons, z]
  · intro h
    have z (k : ℕ) : Nat.ofDigits 10 (List.replicate k 9) = 10^k - 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
        have : 0 < 10^k := Nat.pow_pos (by decide)
        omega
    have eq := uniqueBlock a.reverse (List.replicate t 9)
      (by simp [la]) ha (by simp) (by rw [z, h])
    have e := congrArg List.reverse eq
    simp at e
    rw [e, z]
