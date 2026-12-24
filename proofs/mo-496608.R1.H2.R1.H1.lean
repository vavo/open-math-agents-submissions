import OMAReductions.R_mo_496608_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_496608_R1_H2_R1.H1 := by
  classical
  intro n m h
  choose K inst hk sol using h
  let : ∀ i, Field (K i) := inst
  choose x hx using sol
  let R := ∀ i, K i
  let S : Submonoid R :=
    { carrier := {r | ∃ d : ℕ, 0 < d ∧ (d : R) = r}
      one_mem' := ⟨1, by decide, Nat.cast_one⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a*b, Nat.mul_pos ha hb, Nat.cast_mul a b⟩ }
  have dis : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨d, hd, rfl⟩
    have z : (d : R) = 0 := Ideal.mem_bot.mp hz
    have e := congrArg (Pi.evalRingHom K d) z
    rw [map_natCast, map_zero] at e
    exact (Nat.not_le.mpr (hk d)) (Nat.le_of_dvd hd ((ringChar.spec (K d) d).mp e))
  obtain ⟨P, prime, _, avoid⟩ := Ideal.exists_le_prime_disjoint ⊥ S dis
  let F := FractionRing (R ⧸ P)
  let g : R →+* F := (algebraMap (R ⧸ P) F).comp (Ideal.Quotient.mk P)
  have : CharP F 0 := by
    constructor
    intro d
    rw [zero_dvd_iff]
    refine ⟨fun e => ?_, fun e => by rw [e, Nat.cast_zero]⟩
    by_contra ne
    have zero : g (d : R) = 0 := by rw [map_natCast, e]
    have mem : (d : R) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply IsFractionRing.injective (R ⧸ P) F
      rw [map_zero]
      exact zero
    exact Set.disjoint_left.mp avoid mem ⟨d, Nat.pos_of_ne_zero ne, rfl⟩
  let y : Fin m → Fin n → R := fun i a t => x t i a
  refine ⟨F, inferInstance, CharP.charP_to_charZero F, fun i a => g (y i a), ?_⟩
  intro i j ne
  have eq : (∏ a, (y i a - y j a))^2 = 1 := by
    funext t
    change Pi.evalRingHom K t ((∏ a, (y i a - y j a))^2) = Pi.evalRingHom K t 1
    rw [map_pow, map_prod, map_one]
    exact hx t i j ne
  simpa only [map_pow, map_prod, map_sub, map_one] using congrArg g eq
