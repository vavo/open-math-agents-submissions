import OMAReductions.R_oeis_a336744_R2_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a336744_R2_H2_R1.H3 := by
  intro h d t he
  have table : ∀ x y : Fin 10, (y.val^2 + 75) % 10 = (2*x.val+8)^2 % 10 →
      (2*x.val+3+y.val) % 10 = 0 ∨ (2*x.val+3) % 10 = y.val := by
    decide +kernel
  have hm := table ⟨h%10, by omega⟩ ⟨d%10, by omega⟩
  have eq := congrArg (fun x : ℕ => x % 10) he
  dsimp at hm eq
  have hn : ((d%10) ^ 2 + 75) % 10 = (2*(h%10)+8)^2 % 10 := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using eq
  rcases hm hn with hp | hp
  · let r := (2*h+3+d)/10
    have hr : 10*r = 2*h+3+d := by unfold r; omega
    refine ⟨r, ?_⟩
    nlinarith only [he, congrArg (fun x : ℕ => x^2) hr,
      congrArg (fun x : ℕ => x * (2*h+3)) hr]
  · have hd : d < 2*h+8 := by nlinarith
    let r := (2*h+3-d)/10
    have hr : 10*r + d = 2*h+3 := by unfold r; omega
    refine ⟨r, ?_⟩
    nlinarith only [he, congrArg (fun x : ℕ => x^2) hr,
      congrArg (fun x : ℕ => x * (10*r)) hr]
