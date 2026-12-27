import Shift
namespace OMA.S_oeis_a055190

def tally (l : List ℕ) (f : ℕ → ℕ) := (l.map f).sum

def indic (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem tallyReport (l : List ℕ) (f : ℕ → ℕ) (k : ℕ) :
    tally l (fun v => indic (f v = k)) = (l.map f).count k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tally at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq]
    rw [ih]
    unfold indic
    split <;> omega

def labels (t : ℕ) := (written t).reverse.dedup.reverse

def direct (t v : ℕ) : Prop := C t v = 0 ∧ R t v = 2
def instant (t v : ℕ) : Prop := C t v = 1 ∧ 0 < R t v

instance (t v : ℕ) : Decidable (direct t v) := by unfold direct; infer_instance
instance (t v : ℕ) : Decidable (instant t v) := by unfold instant; infer_instance

theorem balance (t v : ℕ) :
    indic (C (t+1) v = 2) + indic (instant t v) =
    indic (C t v = 1) + indic (direct t v) := by
  by_cases h : C t v = 0
  · simp [indic,instant,direct,update,h]
  by_cases g : C t v = 1
  · by_cases k : R t v = 0
    · simp [indic,instant,direct,update,g,k]
    · simp [indic,instant,direct,update,g,k,Nat.pos_of_ne_zero k]
  have e : C (t+1) v ≠ 2 := by have := growth (Nat.pos_of_ne_zero h);omega
  simp [indic,instant,direct,e,g,h]

theorem onList (t : ℕ) (L : List ℕ) :
    (L.map (C (t+1))).count 2 + tally L (fun v => indic (instant t v)) =
    (L.map (C t)).count 1 + tally L (fun v => indic (direct t v)) := by
  rw [← tallyReport, ← tallyReport]
  induction L with
  | nil => rfl
  | cons a l ih =>
    unfold tally at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    have e := balance t a
    omega

theorem retain (t : ℕ) :
    ((labels (t+1)).map (C t)).count 1 = R t 1 := by
  let L := (labels (t+1)).filter (fun w => decide (0 < C t w))
  have perm : L.Perm (labels t) := by
    apply (List.perm_ext_iff_of_nodup
      (by unfold L labels;exact List.Nodup.filter _ ((List.reverse_perm _).nodup_iff.mpr (List.nodup_dedup _)))
      (by unfold labels;exact (List.reverse_perm _).nodup_iff.mpr (List.nodup_dedup _))).mpr
    intro w
    simp [L,labels,C,List.count_pos_iff,written]
    exact Or.inr
  have remove (l : List ℕ) :
      (l.map (C t)).count 1 =
        ((l.filter (fun w => decide (0 < C t w))).map (C t)).count 1 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : 0 < C t a
      · simp [h,List.count_cons,ih]
      · have z : C t a = 0 := by omega
        simp [z,ih]
  rw [remove]
  exact (perm.map (C t)).count_eq 1

def doubles (t : ℕ) := tally (labels (t+1)) (fun v => indic (direct t v))
def repeats (t : ℕ) := tally (labels (t+1)) (fun v => indic (instant t v))

theorem flow (t : ℕ) :
    R (t+1) 2 + repeats t = R t 1 + doubles t := by
  have h := onList t (labels (t+1))
  rw [retain] at h
  exact h

#print axioms flow
end OMA.S_oeis_a055190

namespace OMA.S_oeis_a055190

theorem ledger (t : ℕ) (ht : 1 ≤ t) :
    C t 1 + total doubles t = C (t+1) 2 + total repeats t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t; decide
    have a := ih (by omega)
    have b := flow t
    have p : 0 < C t 1 := Nat.lt_of_lt_of_le (by decide : 0 < C 1 1) (mono (by omega))
    have q : 0 < C (t+1) 2 := Nat.lt_of_lt_of_le (by decide : 0 < C 2 2) (mono (by omega))
    rw [update,total,update (t+1),total,if_pos p,if_pos q]
    omega

theorem forcedLedger {b m : ℕ} (hm : 1 < m)
    (miss : ∀ t, m ∉ written t) (win : Window b m 1 2) :
    total repeats b = total doubles b + (C (b+(m-1)) 2 - C (b+1) 2) := by
  have hb := win.1
  have e := ledger b (by omega)
  have hs := sync hm miss win
  have bound : C (b+1) 2 ≤ C (b+(m-1)) 2 := mono (by omega)
  omega

#print axioms forcedLedger
end OMA.S_oeis_a055190
