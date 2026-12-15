import OMAReductions.R_oeis_a274605_R1

open OMA.S_oeis_a274605

namespace PowerGap

-- Squares are counted by their roots. Only the nonsquares need a table.
def cap (b : ℕ) := if b = 3 then 796 else if b = 4 then 151 else 56

def raw : List ℕ := (List.range' 3 26).flatMap fun b =>
  (List.range (cap b)).map (fun a => a^b)

def collapse : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
    if x = y then collapse (y :: xs) else x :: collapse (y :: xs)

theorem mem_collapse (n : ℕ) (l : List ℕ) : n ∈ collapse l ↔ n ∈ l := by
  induction l with
  | nil => simp [collapse]
  | cons x l ih =>
    cases l with
    | nil => simp [collapse]
    | cons y ys =>
      rw [collapse]
      split
      · subst x; rw [ih]; simp
      · simp only [List.mem_cons, ih]

def extras (m : ℕ) : List ℕ :=
  collapse ((raw.filter fun x => decide (x < m ∧ x.sqrt ^ 2 ≠ x)).insertionSort (· ≤ ·))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked :
    (extras 503284356).length = 834 ∧ (extras 503284375).length = 834 ∧
    (extras 503284356).IsChain (· < ·) ∧ (extras 503284375).IsChain (· < ·) := by
  decide +kernel

theorem mem_extra (m x : ℕ) (hm : m ≤ 503284375) :
    x ∈ extras m ↔ x < m ∧ IsPerfectPower x ∧ x.sqrt ^ 2 ≠ x := by
  rw [extras, mem_collapse, List.mem_insertionSort, List.mem_filter, decide_eq_true_eq]
  simp only [raw, List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨b, ⟨hb, _⟩, a, _, rfl⟩, hx, ns⟩
    have hpos : 0 < a ^ b := Nat.pos_of_ne_zero (by intro h; apply ns; rw [h]; decide)
    exact ⟨hx, ⟨hpos, a, b, by omega, rfl⟩, ns⟩
  · rintro ⟨hx, ⟨hp, a, b, hb, rfl⟩, ns⟩
    have ha : 2 ≤ a := by
      by_contra! h
      interval_cases a
      · simp [zero_pow (show b ≠ 0 by omega)] at hp
      · simp at ns
    have hb3 : 3 ≤ b := by
      by_contra! h
      have : b = 2 := by omega
      subst b
      exact ns (by rw [Nat.sqrt_eq'])
    have huge (c d : ℕ) (hc : c ≤ a) (hd : d ≤ b) : c ^ d < 503284375 :=
      (Nat.pow_le_pow_left hc d).trans_lt
        ((Nat.pow_le_pow_right (by omega : 0 < a) hd).trans_lt (hx.trans_le hm))
    have small : b < 29 := by
      by_contra! h
      exact (by decide : ¬ (2:ℕ)^29 < 503284375) (huge 2 29 ha h)
    refine ⟨⟨b, ⟨hb3, by omega⟩, a, ?_, rfl⟩, hx, ns⟩
    unfold cap
    split
    · by_contra! h
      exact (by decide : ¬ (796:ℕ)^3 < 503284375) (huge 796 3 h hb3)
    split
    · by_contra! h
      exact (by decide : ¬ (151:ℕ)^4 < 503284375) (huge 151 4 h (by omega))
    · by_contra! h
      exact (by decide : ¬ (56:ℕ)^5 < 503284375) (huge 56 5 h (by omega))

theorem rank (m : ℕ) (hm : m ≤ 503284375) (pos : 0 < m)
    (chain : (extras m).IsChain (· < ·)) (len : (extras m).length = 834)
    (power : IsPerfectPower m) :
    Nat.nth IsPerfectPower ((m-1).sqrt + 834) = m := by
  classical
  let S := (Finset.Icc 1 (m-1).sqrt).image (fun a => a^2)
  have memS (x : ℕ) : x ∈ S ↔ 0 < x ∧ x < m ∧ x.sqrt ^ 2 = x := by
    simp only [S, Finset.mem_image, Finset.mem_Icc, Nat.le_sqrt']
    constructor
    · rintro ⟨a, ⟨ha,hb⟩,rfl⟩
      exact ⟨pow_pos ha _, by omega, by rw [Nat.sqrt_eq']⟩
    · rintro ⟨hx,hlt,hs⟩
      exact ⟨x.sqrt, ⟨by nlinarith,by omega⟩,hs⟩
  have hs : S.card = (m-1).sqrt := by
    have inj : Function.Injective (fun a : ℕ => a^2) := by
      intro a b h
      simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt h
    rw [Finset.card_image_of_injective _ inj,Nat.card_Icc]
    omega
  have dis : Disjoint S (extras m).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx he
    exact ((mem_extra m x hm).mp (List.mem_toFinset.mp he)).2.2 ((memS x).mp hx).2.2
  have eq : ((Finset.range m).filter IsPerfectPower) = S ∪ (extras m).toFinset := by
    ext x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_union, memS, List.mem_toFinset, mem_extra m x hm]
    constructor
    · rintro ⟨lt, h⟩
      by_cases e : x.sqrt^2 = x
      · exact Or.inl ⟨h.1,lt,e⟩
      exact Or.inr ⟨lt,h,e⟩
    · rintro (⟨h,lt,e⟩|⟨lt,h,_⟩)
      · exact ⟨lt,h,x.sqrt,2,by decide,e⟩
      exact ⟨lt,h⟩
  have count : Nat.count IsPerfectPower m = (m-1).sqrt + 834 := by
    rw [Nat.count_eq_card_filter_range,eq,Finset.card_union_of_disjoint dis,hs,
      List.toFinset_card_of_nodup chain.pairwise.nodup,len]
  rw [← count]
  exact Nat.nth_count power

end PowerGap

theorem OMA.solution : OMA.R_oeis_a274605_R1.H1 := by
  obtain ⟨ll,lr,cl,cr⟩ := PowerGap.checked
  have left : pp 23268 = 503284356 := by
    unfold pp
    rw [show 23268 - 1 = Nat.sqrt (503284356 - 1) + 834 by decide +kernel]
    exact PowerGap.rank _ (by decide) (by decide) cl ll ⟨by decide,22434,2,by decide,by decide⟩
  have right : pp (23268+1) = 503284375 := by
    unfold pp
    rw [show 23268 + 1 - 1 = Nat.sqrt (503284375 - 1) + 834 by decide +kernel]
    exact PowerGap.rank _ (by decide) (by decide) cr lr ⟨by decide,55,5,by decide,by decide⟩
  rintro ⟨q,hq,lo,hi⟩
  rw [left] at lo
  rw [right] at hi
  have composite : ∃ d : ℕ, 1 < d ∧ d < q ∧ d ∣ q := by
    interval_cases q
    · exact ⟨29, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨83, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨127, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨23, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨7, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨16519, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
  obtain ⟨d, hd, lt, dv⟩ := composite
  exact ((Nat.dvd_prime hq).mp dv).elim (by omega) (by omega)
