import Lift
import Mathlib.Data.Nat.Digits.Lemmas

namespace OMA.S_oeis_a357449

lemma not_internal {u v} (hv : 0 < v) (hlt : v < u) :
    ¬ (bin u).IsInfix (bin v) := by
  intro h
  simp only [bin, if_neg (show u ≠ 0 by omega), if_neg hv.ne'] at h
  have eq := h.eq_of_length_le (by
    simp only [List.length_reverse]
    exact Nat.le_length_digits_le 2 _ _ hlt.le)
  have d := congrArg List.reverse eq
  simp only [List.reverse_reverse] at d
  have c := congrArg (Nat.ofDigits 2) d
  simp only [Nat.ofDigits_digits] at c
  omega

def Cross (u k : ℕ) : Prop := ∃ l r : List ℕ,
  l ≠ [] ∧ r ≠ [] ∧ bin u = l ++ r ∧ l.IsSuffix (text k) ∧ r.IsPrefix (bin (a k))

lemma crossing_iff {u i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (old : ¬ (bin u).IsInfix (text i)) (large : peak j < u) :
    (bin u).IsInfix (text j) ↔ ∃ k, i ≤ k ∧ k < j ∧ Cross u k := by
  induction j, hij using Nat.le_induction with
  | base =>
    exact ⟨fun h => (old h).elim,fun ⟨k,le,lt,_⟩ => by omega⟩
  | succ j h ih =>
    have bound := (mono (Nat.le_succ j)).1.trans_lt large
    have lt : a j < u := by rw [peak_step] at large; omega
    have no := not_internal (legal (by omega : 0 < j)).1 lt
    have step : text (j+1) = text j ++ bin (a j) := by simp [text,pre,a]
    rw [step,List.infix_append_iff_ne_nil,ih bound]
    change (_ ∨ _ ∨ Cross u j) ↔ _
    constructor
    · rintro (⟨k,le,l,c⟩ | bad | c)
      · exact ⟨k,le,by omega,c⟩
      · exact (no bad).elim
      · exact ⟨j,h,by omega,c⟩
    · rintro ⟨k,le,l,c⟩
      by_cases e : k = j
      · subst k; exact .inr (.inr c)
      · exact .inl ⟨k,le,by omega,c⟩

theorem replay {m i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hm : 0 < m)
    (least : ∀ t : ℕ, 0 < t → t < m → t ∈ pre j)
    (fresh : m ∉ pre j) (eq : a i + peak i = m + peak j) :
    m < a j ↔ ∃ k, i ≤ k ∧ k < j ∧ Cross (m + peak j) k := by
  have old := (legal hi).2.2
  rw [eq] at old
  rw [← crossing_iff hi hij old (by omega)]
  obtain ⟨pos,novel,absent⟩ := legal (by omega : 0 < j)
  constructor
  · intro l
    by_contra bad
    have cand : m ∈ free j := ⟨hm,fresh,bad⟩
    have t := Nat.sInf_le cand
    rw [← formula (by omega : 0 < j)] at t
    omega
  · intro seen
    by_contra! l
    rcases l.eq_or_lt with e|e
    · rw [e] at absent; exact absent seen
    · exact novel (least _ pos e)

def Survives (m j : ℕ) : Prop := ∃ i, 0 < i ∧ i ≤ j ∧
  a i + peak i = m + peak j ∧ ∀ k, i ≤ k → k < j → ¬ Cross (m + peak j) k

theorem omission {m : ℕ} (hm : 0 < m) (skip : ∀ j, a (j+1) ≠ m)
    (smaller : ∀ t, 0 < t → t < m → ∃ j, a (j+1) = t) :
    ∃ N, ∀ j, N ≤ j → ¬ Survives m j := by
  have upto (b : ℕ) (hb : b ≤ m) :
      ∃ N, ∀ t, 0 < t → t < b → t ∈ pre N := by
    induction b with
    | zero => exact ⟨0,fun t ht h => by omega⟩
    | succ b ih =>
      obtain ⟨N,h⟩ := ih (by omega)
      by_cases bz : b = 0
      · exact ⟨N,fun t ht h => by omega⟩
      obtain ⟨r,hr⟩ := smaller b (by omega) hb
      refine ⟨max N (r+2),fun t ht lt => ?_⟩
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|e
      · apply (grow (le_max_right _ _)).subset
        have mem : a (r+1) ∈ pre (r+2) := by rw [pre]; simp [a]
        rwa [e,← hr]
      · exact (grow (le_max_left _ _)).subset (h t ht e)
  obtain ⟨N,h⟩ := upto m le_rfl
  refine ⟨N,?_⟩
  rintro j l ⟨i,hi,hij,e,no⟩
  have fresh : m ∉ pre j := by
    intro mem
    obtain ⟨t,_,eq⟩ := mem_before mem
    cases t with
    | zero => simp [a,next,pre] at eq; omega
    | succ t => exact skip t eq
  have least := fun t ht lt => (grow l).subset (h t ht lt)
  have guard := replay hi hij hm least fresh e
  obtain ⟨p,novel,_⟩ := legal (by omega : 0 < j)
  have ne : a j ≠ m := by cases j with
                            | zero => omega
                            | succ j => exact skip j
  have lo : m ≤ a j := le_of_not_gt fun lt => novel (least _ p lt)
  obtain ⟨k,lk,rk,c⟩ := guard.mp (lt_of_le_of_ne lo (Ne.symm ne))
  exact no k lk rk c

theorem viaSurvival (hs : ∀ m, 0 < m → ∀ N, ∃ j, N ≤ j ∧ Survives m j) :
    ∀ m, 0 < m → ∃ j, a (j+1) = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_contra bad
    obtain ⟨N,h⟩ := omission hm (fun t e => bad ⟨t,e⟩) (fun t ht lt => ih t lt ht)
    obtain ⟨j,l,s⟩ := hs m hm N
    exact h j l s
#print axioms crossing_iff
#print axioms replay
#print axioms omission
#print axioms viaSurvival
end OMA.S_oeis_a357449
