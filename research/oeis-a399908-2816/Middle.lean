import Diagonal
import Mathlib.Tactic.Linarith
open Finset
open scoped Classical
namespace OMA.S_oeis_a399908
variable {a : ℕ → ℕ → ℕ}

lemma twice (j : ℕ) : 2*T j = j*(j+1) := by
  induction j with
  | zero => simp [T]
  | succ j ih => rw [Tstep]; nlinarith

lemma positive_cost (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d) :
    D.card * (D.card + 1) ≤ 2 * ∑ d ∈ D, d := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with he|hn
    · simp [he]
    let m := D.max' hn
    have hm : m ∈ D := max'_mem D hn
    have b : D ⊆ Icc 1 m := fun d hd => mem_Icc.mpr ⟨pos d hd,le_max' D d hd⟩
    have c := card_le_card b
    rw [Nat.card_Icc] at c
    have h := ih (D.erase m) (erase_ssubset hm) (fun d hd => pos d (mem_of_mem_erase hd))
    have u := card_erase_add_one hm
    have g := sum_erase_add _ (fun d => d) hm
    rw [← u, Nat.succ_mul, Nat.mul_add, Nat.mul_one]
    omega

lemma floor_tri (g : greedy a) (r k : ℕ) : T k ≤ partialSum a r k := by
  have inj : Function.Injective (a r) := by
    intro x y eq
    rcases lt_trichotomy x y with lt|lt|lt
    · exact ((g r y).1.2.1 x lt eq).elim
    · exact lt
    · exact ((g r x).1.2.1 y lt eq.symm).elim
  have l := positive_cost ((range k).image (a r)) (by
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact (g r t).1.1)
  rw [card_image_of_injective _ inj,card_range,sum_image inj.injOn,← twice] at l
  unfold partialSum
  omega

lemma packed (g : greedy a) (r t : ℕ) (rt : r ≤ t) :
    (slots a r (T t)).card ≤ T (t-r) := by
  induction r with
  | zero =>
    have h := card_filter_le (s:=Icc 1 (T t)) (p := free a 0)
    simpa [slots,Nat.card_Icc] using h
  | succ r ih =>
    have w := ih (by omega)
    rw [show t-r=t-(r+1)+1 by omega] at w
    exact gap g w

lemma left_over (g : greedy a) (r X t : ℕ) (m : X < T (t+1)) :
    X ≤ (slots a r X).card + r*t := by
  induction r with
  | zero =>
    have e : slots a 0 X = Icc 1 X :=
      filter_true_of_mem (fun _ _ i hi => (Nat.not_lt_zero i hi).elim)
    rw [e,Nat.card_Icc];omega
  | succ r ih =>
    let P := (Icc 1 t).image (partialSum a r)
    have size : P.card ≤ t := by
      apply card_image_le.trans
      rw [Nat.card_Icc];omega
    have sub : slots a r X ⊆ slots a (r+1) X ∪ P := by
      intro x hx
      obtain ⟨q,hf⟩ := mem_filter.mp hx
      by_cases u : x ∈ P
      · exact mem_union_right _ u
      apply mem_union_left
      refine mem_filter.mpr ⟨q,?_⟩
      intro i hi j hj eq
      rcases lt_or_eq_of_le (show i ≤ r by omega) with z|rfl
      · exact hf i z j hj eq
      have l := (floor_tri g i j).trans (eq.le.trans (mem_Icc.mp q).2)
      have ub := Tmono.lt_iff_lt.mp (l.trans_lt m)
      exact u (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,by omega⟩,eq⟩)
    have h := (card_le_card sub).trans (card_union_le ..)
    rw [Nat.succ_mul]
    omega
end OMA.S_oeis_a399908
