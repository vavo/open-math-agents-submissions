import Base
namespace OMA.S_oeis_a274318
variable {T : ℕ → ℕ → ℕ}

lemma legal (hT : IsSudokuArray T) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 ≤ T n k ∧ ∀ a b, 1 ≤ a → 1 ≤ b → Precedes a b n k → SameLine a b n k →
    T a b ≠ T n k := by
  change T n k ∈ {v : ℕ | 1 ≤ v ∧ ∀ a b, 1 ≤ a → 1 ≤ b → Precedes a b n k →
    SameLine a b n k → T a b ≠ v}
  rw [hT n k hn hk]
  apply Nat.sInf_mem
  let F := Finset.range (n+k+1)
  refine ⟨(F.sup fun a => F.sup (T a)) + 1, Nat.succ_pos _, ?_⟩
  intro a b ha hb hp _
  unfold Precedes at hp
  have h₁ : a ∈ F := Finset.mem_range.mpr (by omega)
  have h₂ : b ∈ F := Finset.mem_range.mpr (by omega)
  exact Nat.ne_of_lt (Nat.lt_succ_of_le
    (le_trans (Finset.le_sup (f := T a) h₂)
      (Finset.le_sup (f := fun a => F.sup (T a)) h₁)))

open Classical in
noncomputable def A (T : ℕ → ℕ → ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | x+1 => A T v x + if ∃ y, x+1 < y ∧ T y (x+1) = v then 1 else 0

lemma rise {y x v z : ℕ} (h : T y x = v) (hy : x < y) (hz : z < x) :
    A T v z < A T v x := by
  have hm : Monotone (A T v) := monotone_nat_of_le_succ fun i => by
    rw [A]
    omega
  cases x with
  | zero => omega
  | succ x =>
    have := hm (show z ≤ x by omega)
    conv_rhs => rw [A, if_pos ⟨y, hy, h⟩]
    omega

theorem barrier (hT : IsSudokuArray T) (C : ℕ → ℕ)
    (sep : ∀ u v x y, 1 ≤ x → x < y → T y x = u → T (y+1) x = v → u < v →
      A T u x + C u < A T v x + C v)
    (v x y : ℕ) (hx : 1 ≤ x) (h : T y x = v) (hy : x < y) :
    y ≤ x + A T v x + C v := by
  induction v using Nat.strong_induction_on generalizing x y with
  | h v ih =>
    induction x using Nat.strong_induction_on generalizing y with
    | h x ihx =>
      have ha := rise h hy (show 0 < x from hx)
      cases y with
      | zero => omega
      | succ y =>
        by_cases hxy : x < y
        · have hv : 1 ≤ v := h ▸ (legal hT (by omega : 1 ≤ y+1) hx).1
          by_cases he : ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ Precedes a b y x ∧
              SameLine a b y x ∧ T a b = v
          · obtain ⟨a,b,ha',hb,hp,hl,hh⟩ := he
            have hne : b ≠ x := by
              intro eq
              subst b
              unfold Precedes at hp
              exact (legal hT (by omega : 1 ≤ y+1) hx).2 a x ha' hx
                (Or.inl (by omega)) (Or.inr (Or.inl rfl)) (hh.trans h.symm)
            unfold Precedes at hp
            unfold SameLine at hl
            have hb' : b < x := by omega
            have := ihx b hb' a hb hh (by omega)
            have := rise h hy hb'
            omega
          · have hu : T y x ≤ v := by
              rw [hT y x (by omega) hx]
              exact Nat.sInf_le ⟨hv, fun a b pa pb p l e => he ⟨a,b,pa,pb,p,l,e⟩⟩
            have hn := (legal hT (by omega : 1 ≤ y+1) hx).2 y x (by omega) hx
              (Or.inl (by omega)) (Or.inr (Or.inl rfl))
            have huv : T y x < v := by omega
            have := ih (T y x) huv x y hx rfl hxy
            have := sep _ _ _ _ hx hxy rfl h huv
            omega
        · omega
end OMA.S_oeis_a274318
