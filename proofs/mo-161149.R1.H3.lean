import OMAReductions.R_mo_161149_R1

-- Normalization and triangular representative adapted from @mjkang-estrella
-- https://github.com/lefttosolve2/open-math-agents/pull/275467
open OMA.S_mo_161149

lemma z2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  have hdec : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  exact hdec a h

lemma z2_neg (a : ZMod 2) : -a = a := by
  have hdec : ∀ b : ZMod 2, -b = b := by decide
  exact hdec a

lemma z2_sub (a b : ZMod 2) : a - b = a + b := by
  have hdec : ∀ x y : ZMod 2, x - y = x + y := by decide
  exact hdec a b

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  have hdec : ∀ b : ZMod 2, b + b = 0 := by decide
  exact hdec a

noncomputable def eb (i : ℕ) : V := Finsupp.single i 1

lemma eb_add_self (i : ℕ) : eb i + eb i = 0 := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [eb, Finsupp.add_apply, z2_add_self]
  · simp [eb, Finsupp.add_apply, Finsupp.single_apply, hk]

lemma coeff_eq_one_of_mem {x : V} {i : ℕ} (hi : i ∈ x.support) : x i = 1 :=
  z2_eq_one (Finsupp.mem_support_iff.mp hi)

lemma mix2_two (a : ZMod 2) : a * 2 = 0 := by
  have hdec : ∀ b : ZMod 2, b * 2 = 0 := by decide
  exact hdec a

lemma mix2_three (a : ZMod 2) : a * 3 = a := by
  have hdec : ∀ b : ZMod 2, b * 3 = b := by decide
  exact hdec a

lemma mix2_four (a : ZMod 2) : a * 4 = 0 := by
  have hdec : ∀ b : ZMod 2, b * 4 = 0 := by decide
  exact hdec a

lemma mix2_five (a : ZMod 2) : a * 5 = a := by
  have hdec : ∀ b : ZMod 2, b * 5 = b := by decide
  exact hdec a

lemma mix2_six (a : ZMod 2) : a * 6 = 0 := by
  have hdec : ∀ b : ZMod 2, b * 6 = 0 := by decide
  exact hdec a

lemma z2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by simp [z2_add_self]
    _ = (a + b) + b := by abel
    _ = b := by rw [h]; simp

lemma eq_sum_single {F : V → ZMod 2} (h0 : F 0 = 0)
    (hadd : ∀ a b, F (a + b) = F a + F b) (x : V) :
    F x = ∑ j ∈ x.support, F (eb j) := by
  induction x using Finsupp.induction with
  | zero => simp [h0]
  | single_add a b f ha hb ih =>
    have hb1 : b = 1 := z2_eq_one hb
    subst hb1
    have hsupp : (Finsupp.single a (1 : ZMod 2) + f).support = insert a f.support := by
      rw [Finsupp.support_add_eq]
      · simp [Finsupp.support_single_ne_zero]
      · simp [Finsupp.support_single_ne_zero, ha]
    rw [hadd, ih, hsupp, Finset.sum_insert ha]
    simp only [eb]

lemma skew_aux : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 : ZMod 2,
    a2 + a1 + a9 + a7 = 0 → a7 + a8 + a3 + a4 = 0 → a5 + a8 + a9 + a6 = 0 →
    a1 + a3 = (a6 + a4) + (a2 + a5) := by decide

noncomputable def Skew (c : V → V → ZMod 2) (x y : V) : ZMod 2 :=
  c x y + c y x

lemma skew_comm (c : V → V → ZMod 2) (x y : V) : Skew c x y = Skew c y x := by
  simp [Skew, add_comm]

lemma skew_add_left {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (x1 x2 y : V) : Skew c (x1 + x2) y = Skew c x1 y + Skew c x2 y := by
  have h1 := hc x1 x2 y
  have h2 := hc y x1 x2
  have h3 := hc x1 y x2
  dsimp only at h1 h2 h3
  rw [add_comm y x1] at h2
  rw [add_comm y x2] at h3
  simp only [z2_sub] at h1 h2 h3
  simp only [Skew]
  exact skew_aux _ _ _ _ _ _ _ _ _ h1 h2 h3

lemma skew_add_right {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (x y1 y2 : V) : Skew c x (y1 + y2) = Skew c x y1 + Skew c x y2 := by
  rw [skew_comm c x (y1 + y2), skew_add_left hc y1 y2 x, skew_comm c y1 x,
    skew_comm c y2 x]

lemma skew_zero_left {c : V → V → ZMod 2} (hc0L : ∀ y, c 0 y = 0)
    (hc0R : ∀ x, c x 0 = 0) (y : V) : Skew c 0 y = 0 := by
  simp [Skew, hc0L, hc0R]

lemma cocycle_apply_zero_right {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (x : V) : c x 0 = c 0 0 := by
  have h := hc x 0 0
  dsimp only at h
  simp only [add_zero, zero_add, z2_sub] at h
  have hdec : ∀ a b : ZMod 2, ((a + b) + b) + b = 0 → b = a := by decide
  exact hdec _ _ h

lemma cocycle_apply_zero_left {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (y : V) : c 0 y = c 0 0 := by
  have h := hc 0 0 y
  dsimp only at h
  simp only [add_zero, zero_add, z2_sub] at h
  have hdec : ∀ a b : ZMod 2, ((a + a) + a) + b = 0 → a = b := by decide
  exact hdec _ _ h

lemma exists_normalized (c : V → V → ZMod 2) (hc : Cocycle2 (fun _ a => a) c) :
    ∃ c1 : V → V → ZMod 2, Cocycle2 (fun _ a => a) c1 ∧
      (∀ x, c1 x 0 = 0) ∧ (∀ y, c1 0 y = 0) ∧ ∀ x y, c x y = c1 x y + c 0 0 := by
  refine ⟨fun x y => c x y + c 0 0, ?_, ?_, ?_, ?_⟩
  · intro x y z
    have h := hc x y z
    dsimp only at h ⊢
    simp only [z2_sub] at h ⊢
    ring_nf at h ⊢
    simp only [mix2_four, add_zero] at ⊢
    exact h
  · intro x
    show c x 0 + c 0 0 = 0
    rw [cocycle_apply_zero_right hc]
    exact z2_add_self _
  · intro y
    show c 0 y + c 0 0 = 0
    rw [cocycle_apply_zero_left hc]
    exact z2_add_self _
  · intro x y
    show c x y = (c x y + c 0 0) + c 0 0
    rw [add_assoc, z2_add_self, add_zero]

noncomputable def Beta (c : V → V → ZMod 2) (i j : ℕ) : ZMod 2 :=
  if i < j then Skew c (eb i) (eb j) else if i = j then c (eb i) (eb i) else 0

noncomputable def Bhat (c : V → V → ZMod 2) (x y : V) : ZMod 2 :=
  Finsupp.sum x fun i xi => Finsupp.sum y fun j yj => xi * yj * Beta c i j

lemma Bhat_add_left (c : V → V → ZMod 2) (x1 x2 y : V) :
    Bhat c (x1 + x2) y = Bhat c x1 y + Bhat c x2 y := by
  unfold Bhat
  exact Finsupp.sum_add_index (fun i _ => by simp) (fun i _ a b => by
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring)

lemma Bhat_add_right (c : V → V → ZMod 2) (x y1 y2 : V) :
    Bhat c x (y1 + y2) = Bhat c x y1 + Bhat c x y2 := by
  have step : ∀ i xi,
      (Finsupp.sum (y1 + y2) fun j yj => xi * yj * Beta c i j) =
        (Finsupp.sum y1 fun j yj => xi * yj * Beta c i j) +
          (Finsupp.sum y2 fun j yj => xi * yj * Beta c i j) :=
    fun i xi => Finsupp.sum_add_index (fun j _ => by simp) (fun j _ a b => by ring)
  unfold Bhat
  calc Finsupp.sum x (fun i xi => Finsupp.sum (y1 + y2) fun j yj => xi * yj * Beta c i j)
      = Finsupp.sum x (fun i xi =>
          (Finsupp.sum y1 fun j yj => xi * yj * Beta c i j) +
            (Finsupp.sum y2 fun j yj => xi * yj * Beta c i j)) := by
        congr 1
        funext i xi
        exact step i xi
    _ = (Finsupp.sum x fun i xi => Finsupp.sum y1 fun j yj => xi * yj * Beta c i j) +
          (Finsupp.sum x fun i xi => Finsupp.sum y2 fun j yj => xi * yj * Beta c i j) := by
        simp only [Finsupp.sum]
        rw [Finset.sum_add_distrib]

lemma Bhat_zero_left (c : V → V → ZMod 2) (y : V) : Bhat c 0 y = 0 := by
  simp [Bhat]

lemma Bhat_zero_right (c : V → V → ZMod 2) (x : V) : Bhat c x 0 = 0 := by
  simp [Bhat]

lemma Bhat_single_single (c : V → V → ZMod 2) (i j : ℕ) :
    Bhat c (eb i) (eb j) = Beta c i j := by
  simp [Bhat, eb]

lemma Bhat_eb_left_eq_zero {c : V → V → ZMod 2} {i : ℕ} {y : V}
    (hy : ∀ j ∈ y.support, j < i) : Bhat c (eb i) y = 0 := by
  rw [eq_sum_single (F := fun t => Bhat c (eb i) t) (Bhat_zero_right c (eb i)) (fun a b => Bhat_add_right c (eb i) a b) y]
  apply Finset.sum_eq_zero
  intro j hj
  have hlt := hy j hj
  rw [Bhat_single_single]
  simp [Beta, show ¬ i < j by omega, show i ≠ j by omega]

lemma Bhat_right_eb_eq_skew {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (hc0L : ∀ y, c 0 y = 0) (hc0R : ∀ x, c x 0 = 0) {x : V} {i : ℕ}
    (hx : ∀ j ∈ x.support, j < i) : Bhat c x (eb i) = Skew c x (eb i) := by
  rw [eq_sum_single (F := fun t => Bhat c t (eb i)) (Bhat_zero_left c (eb i)) (fun a b => Bhat_add_left c a b (eb i)) x,
    eq_sum_single (F := fun t => Skew c t (eb i)) (skew_zero_left hc0L hc0R (eb i)) (fun a b => skew_add_left hc a b (eb i)) x]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Bhat_single_single]
  simp [Beta, hx j hj]

noncomputable def bOf (c : V → V → ZMod 2) (x : V) : ZMod 2 :=
  ∑ j ∈ x.support, c (eb j) (x.filter (· < j))

lemma support_add_eb_eq_erase {x : V} {i : ℕ} (hi : i ∈ x.support) :
    (x + eb i).support = x.support.erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [Finsupp.mem_support_iff, Finsupp.add_apply, eb,
      coeff_eq_one_of_mem hi, show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [Finsupp.mem_support_iff, Finsupp.add_apply, eb, Finsupp.single_apply, hj,
      Ne.symm hj, Finset.mem_erase]

lemma filter_lt_eq_add_eb {x : V} {i : ℕ} (hi : i ∈ x.support)
    (hmax : ∀ j ∈ x.support, j ≤ i) : x.filter (· < i) = x + eb i := by
  ext k
  simp only [Finsupp.filter_apply, Finsupp.add_apply]
  by_cases hk : k < i
  · have hik : i ≠ k := Ne.symm (ne_of_lt hk)
    simp [hk, eb, Finsupp.single_apply, hik]
  · by_cases hki : k = i
    · subst hki
      simp [hk, eb, coeff_eq_one_of_mem hi, show (1 : ZMod 2) + 1 = 0 by decide]
    · have hxk : x k = 0 := by
        by_contra hne
        have hk2 : k ∈ x.support := Finsupp.mem_support_iff.mpr hne
        have hle := hmax k hk2
        omega
      simp [hk, eb, Finsupp.single_apply, hki, Ne.symm hki, hxk]

lemma filter_lt_add_eb_of_lt {x : V} {i j : ℕ} (hj : j ∈ (x + eb i).support)
    (hji : j < i) : (x + eb i).filter (· < j) = x.filter (· < j) := by
  ext k
  simp only [Finsupp.filter_apply, Finsupp.add_apply]
  by_cases hk : k < j
  · have hik : i ≠ k := by omega
    simp [hk, eb, Finsupp.single_apply, hik]
  · simp [hk]

lemma bOf_peel {c : V → V → ZMod 2} {x : V} {i : ℕ} (hi : i ∈ x.support)
    (hmax : ∀ j ∈ x.support, j ≤ i) :
    bOf c x = bOf c (x + eb i) + c (eb i) (x + eb i) := by
  have hterm : ∀ j ∈ (x + eb i).support,
      c (eb j) (x.filter (· < j)) = c (eb j) ((x + eb i).filter (· < j)) := by
    intro j hj
    have hj2 : j ∈ (x + eb i).support := hj
    rw [support_add_eb_eq_erase hi] at hj
    have hjsupp : j ∈ x.support := (Finset.mem_erase.mp hj).2
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hji : j < i := by
      have hle := hmax j hjsupp
      omega
    rw [filter_lt_add_eb_of_lt hj2 hji]
  unfold bOf
  rw [← Finset.add_sum_erase _ _ hi, filter_lt_eq_add_eb hi hmax,
    support_add_eb_eq_erase hi, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact hterm j (by rw [support_add_eb_eq_erase hi]; exact hj)

lemma bOf_zero (c : V → V → ZMod 2) : bOf c 0 = 0 := by
  simp [bOf]

lemma D_eq_zero {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (hc0L : ∀ y, c 0 y = 0) (hc0R : ∀ x, c x 0 = 0) :
    ∀ n x y, x.support.card + y.support.card = n →
      c x y + (bOf c y - bOf c (x + y) + bOf c x) + Bhat c x y = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    by_cases hx0 : x = 0
    · subst hx0
      simp [hc0L, bOf_zero, Bhat_zero_left, z2_add_self]
    by_cases hy0 : y = 0
    · subst hy0
      simp [hc0R, bOf_zero, Bhat_zero_right, z2_add_self]
    have hsuppne : (x.support ∪ y.support).Nonempty := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hx0
      exact ⟨j, Finset.mem_union_left _ hj⟩
    obtain ⟨i, hi_union, hi_max⟩ :
        ∃ i, i ∈ x.support ∪ y.support ∧ ∀ j ∈ x.support ∪ y.support, j ≤ i :=
      ⟨(x.support ∪ y.support).max' hsuppne, Finset.max'_mem _ _, fun j hj => Finset.le_max' _ _ hj⟩
    have hmaxx : ∀ j ∈ x.support, j ≤ i :=
      fun j hj => hi_max j (Finset.mem_union_left _ hj)
    have hmaxy : ∀ j ∈ y.support, j ≤ i :=
      fun j hj => hi_max j (Finset.mem_union_right _ hj)
    by_cases hix : i ∈ x.support <;> by_cases hiy : i ∈ y.support
    · -- Case C: i in both supports
      set x' := x + eb i with hx'def
      set y' := y + eb i with hy'def
      have hxsplit : eb i + x' = x := by
        rw [hx'def]
        calc eb i + (x + eb i) = x + (eb i + eb i) := by abel
          _ = x := by rw [eb_add_self, add_zero]
      have hysplit : eb i + y' = y := by
        rw [hy'def]
        calc eb i + (y + eb i) = y + (eb i + eb i) := by abel
          _ = y := by rw [eb_add_self, add_zero]
      have hcardx' : x'.support.card = x.support.card - 1 := by
        rw [hx'def, support_add_eb_eq_erase hix, Finset.card_erase_of_mem hix]
      have hcardpos : 0 < x.support.card := Finset.card_pos.mpr ⟨i, hix⟩
      have ih' := ih (x'.support.card + y.support.card) (by omega) x' y rfl
      have pbx : bOf c x = bOf c x' + c (eb i) x' := bOf_peel hix hmaxx
      have pby : bOf c y = bOf c y' + c (eb i) y' := bOf_peel hiy hmaxy
      have hxy : x + y = x' + y' := by
        rw [← hxsplit, ← hysplit]
        calc (eb i + x') + (eb i + y') = (eb i + eb i) + (x' + y') := by abel
          _ = x' + y' := by rw [eb_add_self, zero_add]
      have pbxy : bOf c (x + y) = bOf c (x' + y') := by rw [hxy]
      have Bey0 : Bhat c (eb i) y' = 0 := by
        apply Bhat_eb_left_eq_zero
        intro j hj
        have hjy : j ∈ y.support := by
          rw [hy'def, support_add_eb_eq_erase hiy] at hj
          exact (Finset.mem_erase.mp hj).2
        have hle := hmaxy j hjy
        have hne : j ≠ i := by
          rw [hy'def, support_add_eb_eq_erase hiy] at hj
          exact (Finset.mem_erase.mp hj).1
        omega
      have hBhatsplit : Bhat c x y =
          (c (eb i) (eb i) + Bhat c (eb i) y') + Bhat c x' (eb i) + Bhat c x' y' := by
        have hBeta_i : Beta c i i = c (eb i) (eb i) := by simp [Beta]
        calc Bhat c x y = Bhat c (eb i + x') (eb i + y') := by rw [hxsplit, hysplit]
          _ = (Bhat c (eb i) (eb i) + Bhat c (eb i) y') +
              (Bhat c x' (eb i) + Bhat c x' y') := by
              rw [Bhat_add_left c (eb i) x' (eb i + y'), Bhat_add_right c (eb i) (eb i) y',
                Bhat_add_right c x' (eb i) y']
          _ = (c (eb i) (eb i) + Bhat c (eb i) y') + Bhat c x' (eb i) + Bhat c x' y' := by
              rw [Bhat_single_single, hBeta_i]; abel
      have harg : x' + y = eb i + (x' + y') := by
        rw [← hysplit]; abel
      have d1 := hc (eb i) x' y
      dsimp only at d1
      rw [hxsplit, harg] at d1
      have d2 := hc (eb i) (eb i) (x' + y')
      dsimp only at d2
      rw [eb_add_self, hc0L] at d2
      have hix'y : i ∈ (x' + y).support := by
        rw [Finsupp.mem_support_iff]
        have hx'i0 : x' i = 0 := by
          rw [hx'def]
          simp [Finsupp.add_apply, eb, coeff_eq_one_of_mem hix,
            show (1 : ZMod 2) + 1 = 0 by decide]
        simp [Finsupp.add_apply, hx'i0, coeff_eq_one_of_mem hiy]
      have hmaxx'y : ∀ j ∈ (x' + y).support, j ≤ i := by
        intro j hj
        have hj2 := Finsupp.support_add hj
        rcases Finset.mem_union.mp hj2 with hjx | hjy
        · have hjx2 : j ∈ x.support := by
            rw [hx'def, support_add_eb_eq_erase hix] at hjx
            exact (Finset.mem_erase.mp hjx).2
          exact hmaxx j hjx2
        · exact hmaxy j hjy
      have pbx'y : bOf c (x' + y) = bOf c (x' + y') + c (eb i) (x' + y') := by
        have h := bOf_peel (c := c) (x := x' + y) (i := i) hix'y hmaxx'y
        have heq : x' + y + eb i = x' + y' := by rw [hy'def]; abel
        rwa [heq] at h
      have heq4 : Bhat c x' y = Bhat c x' (eb i) + Bhat c x' y' := by
        rw [← hysplit]
        exact Bhat_add_right c x' (eb i) y'
      simp only [z2_sub] at ih' d1 d2 ⊢
      rw [pbx, pby, pbxy, hBhatsplit, Bey0]
      have hgoal : (c x y + (((bOf c y' + c (eb i) y') + bOf c (x' + y')) +
            (bOf c x' + c (eb i) x'))) +
          ((c (eb i) (eb i) + 0) + Bhat c x' (eb i) + Bhat c x' y') =
          (c x' y + (bOf c y + bOf c (x' + y) + bOf c x') + Bhat c x' y) +
          ((c x' y + c x y) + c (eb i) (eb i + (x' + y')) + c (eb i) x') +
          ((c (eb i) (x' + y') + 0) + c (eb i) (eb i + (x' + y')) + c (eb i) (eb i)) +
          (Bhat c x' y + Bhat c x' (eb i) + Bhat c x' y') +
          (bOf c (x' + y) + bOf c (x' + y') + c (eb i) (x' + y')) +
          (bOf c y + bOf c y' + c (eb i) y') +
          (-(c x' y + bOf c y + bOf c (x' + y) + Bhat c x' y +
            c (eb i) (eb i + (x' + y')) + c (eb i) (x' + y')) +
            -(c x' y + bOf c y + bOf c (x' + y) + Bhat c x' y +
            c (eb i) (eb i + (x' + y')) + c (eb i) (x' + y'))) := by abel
      rw [hgoal, ih', d1, d2, heq4, pbx'y, pby]
      ring_nf
      simp [mul_two, z2_add_self, mix2_two, mix2_three, mix2_four, mix2_five, mix2_six,
        z2_neg, neg_mul]
    · -- Case A: i in x only
      set x' := x + eb i with hx'def
      have hxsplit : eb i + x' = x := by
        rw [hx'def]
        calc eb i + (x + eb i) = x + (eb i + eb i) := by abel
          _ = x := by rw [eb_add_self, add_zero]
      have hcardx' : x'.support.card = x.support.card - 1 := by
        rw [hx'def, support_add_eb_eq_erase hix, Finset.card_erase_of_mem hix]
      have hcardpos : 0 < x.support.card := Finset.card_pos.mpr ⟨i, hix⟩
      have ih' := ih (x'.support.card + y.support.card) (by omega) x' y rfl
      have pbx : bOf c x = bOf c x' + c (eb i) x' := bOf_peel hix hmaxx
      have hixy : i ∈ (x + y).support := by
        rw [Finsupp.mem_support_iff]
        simp [Finsupp.add_apply, coeff_eq_one_of_mem hix,
          Finsupp.notMem_support_iff.mp hiy]
      have hxy_max : ∀ j ∈ (x + y).support, j ≤ i := by
        intro j hj
        exact hi_max j (Finsupp.support_add hj)
      have pbxy : bOf c (x + y) = bOf c (x' + y) + c (eb i) (x' + y) := by
        have h := bOf_peel (c := c) (x := x + y) (i := i) hixy hxy_max
        have heq : x + y + eb i = x' + y := by rw [hx'def]; abel
        rwa [heq] at h
      have hBey : Bhat c (eb i) y = 0 := by
        apply Bhat_eb_left_eq_zero
        intro j hj
        have hle := hmaxy j hj
        have hne : j ≠ i := by
          rintro rfl
          exact hiy hj
        omega
      have hBhat : Bhat c x y = Bhat c x' y := by
        calc Bhat c x y = Bhat c (eb i + x') y := by rw [hxsplit]
          _ = Bhat c (eb i) y + Bhat c x' y := Bhat_add_left c _ _ _
          _ = Bhat c x' y := by rw [hBey, zero_add]
      have d1 := hc (eb i) x' y
      dsimp only at d1
      rw [hxsplit] at d1
      simp only [z2_sub] at d1 ih' ⊢
      rw [pbx, pbxy, hBhat]
      have hgoal : (c x y + ((bOf c y + (bOf c (x' + y) + c (eb i) (x' + y))) +
            (bOf c x' + c (eb i) x')) + Bhat c x' y) =
          (c x' y + (bOf c y + bOf c (x' + y) + bOf c x') + Bhat c x' y) +
          ((c x' y + c x y) + c (eb i) (x' + y) + c (eb i) x') +
          (-(c x' y) + -(c x' y)) := by abel
      rw [hgoal, ih', d1]
      simp [← neg_add, z2_add_self]
    · -- Case B: i in y only
      set y' := y + eb i with hy'def
      have hysplit : eb i + y' = y := by
        rw [hy'def]
        calc eb i + (y + eb i) = y + (eb i + eb i) := by abel
          _ = y := by rw [eb_add_self, add_zero]
      have hcardy' : y'.support.card = y.support.card - 1 := by
        rw [hy'def, support_add_eb_eq_erase hiy, Finset.card_erase_of_mem hiy]
      have hcardpos : 0 < y.support.card := Finset.card_pos.mpr ⟨i, hiy⟩
      have ih' := ih (x.support.card + y'.support.card) (by omega) x y' rfl
      have pby : bOf c y = bOf c y' + c (eb i) y' := bOf_peel hiy hmaxy
      have hixy : i ∈ (x + y).support := by
        rw [Finsupp.mem_support_iff]
        simp [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hix,
          coeff_eq_one_of_mem hiy]
      have hxy_max : ∀ j ∈ (x + y).support, j ≤ i := by
        intro j hj
        exact hi_max j (Finsupp.support_add hj)
      have pbxy : bOf c (x + y) = bOf c (x + y') + c (eb i) (x + y') := by
        have h := bOf_peel (c := c) (x := x + y) (i := i) hixy hxy_max
        have heq : x + y + eb i = x + y' := by rw [hy'def]; abel
        rwa [heq] at h
      have hBhatsplit : Bhat c x y = Bhat c x (eb i) + Bhat c x y' := by
        rw [← hysplit]
        exact Bhat_add_right c x (eb i) y'
      have hskew : Bhat c x (eb i) = Skew c x (eb i) := by
        apply Bhat_right_eb_eq_skew hc hc0L hc0R
        intro j hj
        have hle := hmaxx j hj
        have hne : j ≠ i := by
          rintro rfl
          exact hix hj
        omega
      have hSadd : Skew c (x + y') (eb i) = Skew c x (eb i) + Skew c y' (eb i) :=
        skew_add_left hc x y' (eb i)
      simp only [Skew] at hSadd hskew
      have hy'add : y' + eb i = y := by
        rw [add_comm]
        exact hysplit
      have d1 := hc x y' (eb i)
      dsimp only at d1
      rw [hy'add] at d1
      simp only [z2_sub] at d1 ih' ⊢
      rw [pby, pbxy, hBhatsplit]
      have hgoal : (c x y + (((bOf c y' + c (eb i) y') + (bOf c (x + y') + c (eb i) (x + y'))) +
            bOf c x)) + (Bhat c x (eb i) + Bhat c x y') =
          (c x y' + (bOf c y' + bOf c (x + y') + bOf c x) + Bhat c x y') +
          ((c y' (eb i) + c (x + y') (eb i)) + c x y + c x y') +
          ((c (x + y') (eb i) + c (eb i) (x + y')) +
            ((c x (eb i) + c (eb i) x) + (c y' (eb i) + c (eb i) y'))) +
          (Bhat c x (eb i) + (c x (eb i) + c (eb i) x)) +
          (-(c x y' + c y' (eb i) + c (x + y') (eb i) + c x (eb i) + c (eb i) x) +
            -(c x y' + c y' (eb i) + c (x + y') (eb i) + c x (eb i) + c (eb i) x)) := by abel
      rw [hgoal, ih', d1, hSadd, hskew]
      ring_nf
      simp [mul_two, z2_add_self, mix2_two, mix2_three, mix2_four, mix2_five, mix2_six,
        z2_neg, neg_mul]
    · exfalso
      rcases Finset.mem_union.mp hi_union with h | h <;> contradiction

lemma bilinear_rep {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (hc0L : ∀ y, c 0 y = 0) (hc0R : ∀ x, c x 0 = 0) (x y : V) :
    c x y = Bhat c x y + (bOf c y - bOf c (x + y) + bOf c x) := by
  have hD := D_eq_zero hc hc0L hc0R (x.support.card + y.support.card) x y rfl
  calc c x y = c x y + (Bhat c x y + Bhat c x y) +
        ((bOf c y - bOf c (x + y) + bOf c x) + (bOf c y - bOf c (x + y) + bOf c x)) := by
        simp [z2_add_self]
    _ = (c x y + (bOf c y - bOf c (x + y) + bOf c x) + Bhat c x y) +
        (Bhat c x y + (bOf c y - bOf c (x + y) + bOf c x)) := by abel
    _ = Bhat c x y + (bOf c y - bOf c (x + y) + bOf c x) := by rw [hD]; simp


private noncomputable def bundled (c : V → V → ZMod 2) : V →+ (V →+ ZMod 2) where
  toFun x := {
    toFun := Bhat c x
    map_zero' := Bhat_zero_right c x
    map_add' := Bhat_add_right c x }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    exact Bhat_zero_left c y
  map_add' := by
    intro x z
    apply AddMonoidHom.ext
    intro y
    exact Bhat_add_left c x z y

theorem OMA.solution : OMA.R_mo_161149_R1.H3 := by
  intro c hc
  obtain ⟨d, hd, hr, hl, h⟩ := exists_normalized c hc
  refine ⟨bundled d, fun x => bOf d x + c 0 0, fun x y => ?_⟩
  change c x y = Bhat d x y + (bOf d y + c 0 0 - (bOf d (x+y) + c 0 0) + (bOf d x + c 0 0))
  rw [h x y, bilinear_rep hd hl hr]
  abel
