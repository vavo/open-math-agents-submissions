import Transfer
namespace Trail

theorem collect {P : ℤ → ℕ → Prop}
    (mono : ∀ i j l, j ≤ l → P i j → P i l)
    (all : ∀ i, 0 ≤ i → ∃ j, P i j)
    (tail : ∃ B : ℤ, ∃ j, ∀ i, B ≤ i → 0 ≤ i → P i j) :
    ∃ j, ∀ i, 0 ≤ i → P i j := by
  have aux (b : ℕ) : ∃ j, ∀ i : ℤ, 0 ≤ i → i ≤ b → P i j := by
    induction b with
    | zero =>
      obtain ⟨j,hj⟩ := all 0 le_rfl
      exact ⟨j,fun i hi h => by obtain rfl : i=0 := (by omega); exact hj⟩
    | succ b ih =>
      obtain ⟨j,hj⟩ := ih
      obtain ⟨k,hk⟩ := all (b+1) (by omega)
      refine ⟨max j k,fun i hi he => ?_⟩
      by_cases h : i = b+1
      · subst i; exact mono _ k _ (by omega) hk
      · exact mono _ j _ (by omega) (hj _ hi (by omega))
  obtain ⟨B,j,hj⟩ := tail
  obtain ⟨k,hk⟩ := aux B.toNat
  refine ⟨max j k,fun i hi => ?_⟩
  by_cases h : B ≤ i
  · exact mono _ j _ (by omega) (hj _ h hi)
  · exact mono _ k _ (by omega) (hk _ hi (by omega))

theorem later {h a d : ℤ} {n m : ℕ} (hn : n ≤ m) (hit : Hit h a d n) : Hit h a d m := by
  obtain ⟨j, hj, he⟩ := hit
  exact ⟨j, hj.trans hn, he⟩

theorem uniform {h : ℤ} (nz : h ≠ 0)
    (all : ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∃ n, Hit h a d n) :
    ∃ n, ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → Hit h a d n := by
  have row (a : ℤ) (ha : 0 ≤ a) : ∃ n, ∀ d : ℤ, 0 ≤ d → Hit h a d n := by
    apply collect (P:=fun d => Hit h a d) (fun _ _ _ => later) (fun d hd => all a d ha hd)
    obtain ⟨j,hj⟩ := all a 0 ha le_rfl
    obtain ⟨B,he⟩ := extend nz hj
    exact ⟨B,j+1,fun d hb hd => he a d hd (.inl rfl) (.inr ⟨rfl,hb⟩)⟩
  have col (d : ℤ) (hd : 0 ≤ d) : ∃ n, ∀ a : ℤ, 0 ≤ a → Hit h a d n := by
    apply collect (P:=fun a => Hit h a d) (fun _ _ _ => later) (fun a ha => all a d ha hd)
    obtain ⟨j,hj⟩ := all 1 d (by decide) hd
    obtain ⟨B,he⟩ := extend nz hj
    exact ⟨B,j+1,fun a hb _ => he a d hd (.inr ⟨rfl,hb⟩) (.inl rfl)⟩
  obtain ⟨j,hj⟩ := all 1 0 (by decide) le_rfl
  obtain ⟨B,hB⟩ := extend nz hj
  obtain ⟨n,hn⟩ := collect (P:=fun d k => ∀ a : ℤ, B ≤ a → 0 ≤ a → Hit h a d k)
    (fun _ _ _ le hd a ba ha => later le (hd a ba ha))
    (fun d hd => by obtain ⟨m,hm⟩ := col d hd; exact ⟨m,fun a _ ha => hm a ha⟩)
    ⟨B,j+1,fun d bd hd a ba _ => hB a d hd (.inr ⟨rfl,ba⟩) (.inr ⟨rfl,bd⟩)⟩
  obtain ⟨m,hm⟩ := collect (P:=fun a k => ∀ d : ℤ, 0 ≤ d → Hit h a d k)
    (fun _ _ _ le ha d hd => later le (ha d hd)) row
    ⟨B,n,fun a ba ha d hd => hn d hd a ba ha⟩
  exact ⟨m,fun a d ha hd => hm a ha d hd⟩

#print axioms uniform
end Trail
