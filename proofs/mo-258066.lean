import OMAStatements.S_mo_258066

open OMA.S_mo_258066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258066.main) := by
  intro h
  let F (a : ℕ) := 3 * ((a + 1) / 3) + 4
  let G (a : ℕ) := 3 * ((a + 2) / 3) + 4
  have hF : Kup 3 F := by
    refine ⟨?_, ?_, ?_, by decide⟩
    · intro a
      dsimp [F]
      omega
    · intro a b hab
      dsimp [F]
      omega
    · intro a
      dsimp [F]
      omega
  have hG : Kup 3 G := by
    refine ⟨?_, ?_, ?_, by decide⟩
    · intro a
      dsimp [G]
      omega
    · intro a b hab
      dsimp [G]
      omega
    · intro a
      dsimp [G]
      omega
  have hmod (a : ℕ) : G a % 3 = 1 := by
    dsimp [G]
    omega
  have hmodFG (a : ℕ) : F a % 3 = G a % 3 := by
    rw [hmod]
    dsimp [F]
    omega
  have hcycle {a b k : ℕ} (hp : PD G a b k) :
      a % 3 = 1 → b = a + 3 → False := by
    induction hp with
    | proj a =>
      intro ha hb
      dsimp [G] at hb
      omega
    | @step a b k _ _ _ ih =>
      intro ha hb
      apply ih
      · omega
      · dsimp [G]
        omega
  have tail {a b k : ℕ} (hp : PD G a b (k + 1)) :
      a < b ∧ b < G a ∧ PD G b (G a) k := by
    cases hp with
    | step hab hb hnext => exact ⟨hab, hb, hnext⟩
  have hbound : Bound G 1 := by
    intro a b k hp
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨_, hb, hnext⟩ := tail hp
        obtain ⟨_, hg, htail⟩ := tail hnext
        have hupper : G b ≤ G a + 3 := by
          dsimp [G] at hb ⊢
          omega
        have hga := hmod a
        have hgb := hmod b
        have hgap : G b = G a + 3 := by omega
        exact (hcycle htail hga hgap).elim
  have hex : PD F 0 2 2 :=
    PD.step (by decide) (by decide) (PD.step (by decide) (by decide) (PD.proj 4))
  have hcontr := (h 3 (by decide) F G hF hG hmodFG 1).mpr hbound 0 2 2 hex
  omega
