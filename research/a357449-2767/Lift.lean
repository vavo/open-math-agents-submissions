import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Infix
namespace OMA.S_oeis_a357449

/-- The binary string of `x`. -/
def bin (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 2 x).reverse

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 0 else
    sInf {m | 0 < m ∧ m ∉ l ∧ ¬ (bin (m + l.foldr max 0)).IsInfix (l.flatMap bin)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

noncomputable def peak (n : ℕ) := (pre n).foldr max 0
noncomputable def text (n : ℕ) := (pre n).flatMap bin
def free (n : ℕ) : Set ℕ := {k | 0 < k ∧ k ∉ pre n ∧ ¬ (bin (k + peak n)).IsInfix (text n)}

lemma formula {n} (h : 0 < n) : a n = sInf (free n) := by
  have ne : pre n ≠ [] := by
    cases n with
    | zero => omega
    | succ n => simp [pre]
  simp only [a, next, if_neg ne]
  rfl

lemma valid {n} (h : 0 < n) (p : 0 < a n) : a n ∈ free n := by
  rw [formula h] at p ⊢
  apply Nat.sInf_mem
  by_contra bad
  rw [Set.not_nonempty_iff_eq_empty.mp bad, Nat.sInf_empty] at p
  omega

lemma grow {i j : ℕ} (h : i ≤ j) : List.IsPrefix (pre i) (pre j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih => exact ih.trans (by rw [pre]; exact List.prefix_append _ _)

lemma mono {i j} (h : i ≤ j) : peak i ≤ peak j ∧ List.IsInfix (text i) (text j) := by
  obtain ⟨u,hu⟩ := grow h
  unfold peak text
  rw [← hu,List.foldr_append,List.flatMap_append]
  refine ⟨?_,List.infix_append_left⟩
  generalize u.foldr max 0 = b
  induction pre i with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact max_le_max_left _ ih

theorem lift {i j} (hi : 0 < i) (h : i < j) (p : 0 < a j)
    (bound : a j + peak j < a i + peak i) :
    a j + peak j - peak i ∈ pre i := by
  obtain ⟨le,sub⟩ := mono h.le
  by_contra used
  have mem : a j + peak j - peak i ∈ free i := by
    refine ⟨by omega, used, ?_⟩
    rw [Nat.sub_add_cancel (by omega : peak i ≤ a j + peak j)]
    intro inf
    exact (valid (by omega) p).2.2 (inf.trans sub)
  have r := Nat.sInf_le mem
  rw [← formula hi] at r
  omega
#print axioms lift

lemma peak_step (i : ℕ) : peak (i+1) = max (peak i) (a i) := by
  unfold peak
  rw [pre,List.foldr_append]
  change (pre i).foldr max (max (a i) 0) = _
  rw [Nat.max_zero]
  generalize a i = b
  induction pre i with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, ih, Nat.max_assoc]

theorem descent {i j : ℕ} (hi : 0 < i) (h : i < j) (p : 0 < a j)
    (d : a j ≤ a i) : peak i < peak j := by
  obtain ⟨le,_⟩ := mono h.le
  by_contra! bad
  have eq : peak i = peak j := by omega
  have fresh := (valid (by omega) p).2.1
  have mem : a j ∈ pre (i+1) := by
    rcases d.eq_or_lt with e|e
    · rw [pre, e]; simp [a]
    · have t := lift hi h p (by omega)
      rw [eq, Nat.add_sub_cancel] at t
      rw [pre]; exact List.mem_append_left _ t
  exact fresh ((grow h).subset mem)

theorem jump {i j : ℕ} (hi : 0 < i) (h : i < j) (p : 0 < a j)
    (hj : peak j = a i) (d : a j < peak i) :
    a j + (a i - peak i) ∈ pre i := by
  have le := (mono h.le).1
  have t := lift hi h p (by omega)
  rwa [show a j + (a i - peak i) = a j + peak j - peak i by omega]
#print axioms descent
#print axioms jump

lemma peak_bound {n x} (h : x ∈ pre n) : x ≤ peak n := by
  unfold peak
  generalize pre n = l at *
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

lemma legal {n : ℕ} (hn : 0 < n) : a n ∈ free n := by
  rw [formula hn]
  apply Nat.sInf_mem
  let m := 2 ^ (text n).length + peak n + 1
  have big : peak n < m := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  have pos := Nat.zero_lt_of_lt big
  refine ⟨m, pos, fun h => ?_, fun h => ?_⟩
  · have := peak_bound h
    exact (Nat.not_le_of_lt big) this
  · have le := h.length_le
    simp only [bin, if_neg (Nat.ne_of_gt (Nat.add_pos_left pos _) : m + peak n ≠ 0), List.length_reverse] at le
    have up := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have lb := Nat.lt_base_pow_length_digits (m := m + peak n) (by decide : 1 < 2)
    have t : 2 ^ (text n).length ≤ m := Nat.le_succ_of_le (Nat.le_add_right _ _)
    exact (Nat.not_lt_of_le (up.trans (t.trans (Nat.le_add_right _ _)))) lb

lemma mem_before {n x} (h : x ∈ pre n) : ∃ j < n, a j = x := by
  induction n with
  | zero => simp [pre] at h
  | succ n ih =>
    rw [pre] at h
    rcases List.mem_append.mp h with left | right
    · obtain ⟨j,l,e⟩ := ih left
      exact ⟨j,by omega,e⟩
    · exact ⟨n,by omega,(List.mem_singleton.mp right).symm⟩

def Front (n m : ℕ) : Prop :=
  ¬ (bin (m + peak n)).IsInfix (text n) ∧
    ∀ t : ℕ, 0 < t → t < m → (bin (t + peak n)).IsInfix (text n)

lemma front_mem {n m} (hn : 0 < n) (hm : 0 < m) (h : Front n m) : m ∈ pre (n+1) := by
  rw [pre]
  by_cases he : m ∈ pre n
  · exact List.mem_append_left _ he
  have cand : m ∈ free n := ⟨hm, he, h.1⟩
  have bound := Nat.sInf_le cand
  rw [← formula hn] at bound
  obtain ⟨pos,_,absent⟩ := legal hn
  have e : a n = m := bound.eq_or_lt.resolve_right (fun lt => absent (h.2 _ pos lt))
  exact List.mem_append_right _ (List.mem_singleton.mpr e.symm)

theorem viaFront (cover : ∀ m, 0 < m → ∃ n, 0 < n ∧ Front n m) :
    (∀ n, 0 < a (n + 1)) ∧ Function.Injective (fun n => a (n + 1)) ∧
    ∀ m, 0 < m → ∃ n, a (n + 1) = m := by
  have ne (i j : ℕ) (h : i < j) : a (i+1) ≠ a (j+1) := by
    intro e
    have hmem : a (i+1) ∈ pre (i+2) := by rw [pre]; simp [a]
    rw [e] at hmem
    exact (legal (Nat.succ_pos j)).2.1 ((grow (by omega : i+2 ≤ j+1)).subset hmem)
  refine ⟨fun _ => (legal (Nat.succ_pos _)).1, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne i j h eq).elim
    · exact h
    · exact (ne j i h eq.symm).elim
  · intro m hm
    obtain ⟨n, hn, h⟩ := cover m hm
    obtain ⟨j,_,eq⟩ := mem_before (front_mem hn hm h)
    cases j with
    | zero => simp [a,pre,next] at eq; omega
    | succ j => exact ⟨j,eq⟩
#print axioms viaFront
end OMA.S_oeis_a357449
