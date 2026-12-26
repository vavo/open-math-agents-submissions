import Mathlib.Data.List.Dedup


/-!
# OEIS A055190: cumulative counting sequence, method A, starting with 4

Source: https://oeis.org/A055190
Credit: Sudharsan Rajendiran

Write 4; then repeatedly append a new segment recording what has been written so far: for each
number `v` written so far, in order of first appearance, append the pair `(count of v, v)`
(adjective before noun). Segments: `4; 1,4; 2,4,1,1; 3,4,3,1,1,2; ...`. The sequence is the
concatenation of the segments. Clark Kimberling conjectured (Mar 25 2013) that every positive
integer occurs.

Conventions: `written k` is the list of all terms in segments `0..k`; the numbers written so far in
order of first appearance are `(W.reverse.dedup).reverse` (Mathlib's `List.dedup` keeps the last
occurrence of each element). The conjecture is stated as: every `m >= 1` is a member of some
`written k`.
-/

namespace OMA.S_oeis_a055190

/-- The segment recording the list `W` written so far: pairs `(count v W, v)` for the distinct
values `v` of `W` in order of first appearance. -/
def nextSeg (W : List ℕ) : List ℕ :=
  (W.reverse.dedup.reverse).flatMap fun v => [W.count v, v]

/-- `written k`: the concatenation of segments `0..k`, starting from the segment `[4]`. -/
def written : ℕ → List ℕ
  | 0 => [4]
  | k + 1 => written k ++ nextSeg (written k)

def C (t v : ℕ) := (written t).count v

def R (t v : ℕ) :=
  ((written t).reverse.dedup.reverse.map (fun w => C t w)).count v

theorem pairCount (S : List ℕ) (f : ℕ → ℕ) (v : ℕ) :
    (S.flatMap (fun w => [f w, w])).count v = (S.map f).count v + S.count v := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.flatMap_cons, List.count_append, ih, List.map_cons, List.count_cons,
      List.count_nil]
    omega

theorem update (t v : ℕ) : C (t+1) v = C t v + R t v + if 0 < C t v then 1 else 0 := by
  unfold C R
  rw [written,List.count_append,nextSeg,pairCount,List.count_reverse,List.count_dedup]
  simp only [List.mem_reverse,List.count_pos_iff,C]
  omega

theorem appears {t w m : ℕ} (hm : 0 < m) (e : C t w = m) : m ∈ written (t+1) := by
  have hw : w ∈ written t := List.count_pos_iff.mp (by change 0 < C t w; omega)
  rw [written,List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨w,by simp [hw],by simp [← e,C]⟩)

def reports (b v : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => reports b v s + R (b+s) v

def Fresh (b v : ℕ) : Prop := C b v = 0 ∧ 0 < R b v

theorem clock {b v : ℕ} (h : Fresh b v) (s : ℕ) :
    C (b+s+1) v = s + reports b v (s+1) ∧ 0 < reports b v (s+1) := by
  induction s with
  | zero => simp [reports,update,h.1,h.2]
  | succ s ih =>
    have eq := ih.1
    have pos := ih.2
    rw [update,if_pos (by change 0 < C (b+s+1) v; omega : 0 < C (b+(s+1)) v),reports]
    rw [show C (b+(s+1)) v = s + reports b v (s+1) from eq]
    omega

def Mark (b v m s : ℕ) : Prop :=
  s + reports b v s ≤ m ∧ m < s + reports b v (s+1)

theorem mustMark {b v m : ℕ} (h : Fresh b v) (hm : 0 < m)
    (miss : ∀ t, m ∉ written t) : ∃ s < m, Mark b v m s := by
  have avoid (s : ℕ) : s + reports b v (s+1) ≠ m :=
    fun e => miss _ (appears hm ((clock h s).1.trans e))
  by_contra bad
  have le (s : ℕ) (hs : s ≤ m) : s + reports b v s ≤ m := by
    induction s with
    | zero => simp [reports]
    | succ s ih =>
      have hn : ¬ Mark b v m s := fun e => bad ⟨s,hs,e⟩
      unfold Mark at hn
      have := ih (by omega)
      have := avoid s
      omega
  have lastBound := le m (Nat.le_refl _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  change k+1 + reports b v (k+1) ≤ k+1 at lastBound
  have := (clock h k).2
  omega

theorem reportsMono {b v i j : ℕ} (h : i ≤ j) :
    reports b v i ≤ reports b v j := by
  induction h with
  | refl => omega
  | step _ ih => rw [reports]; omega

theorem delay {b v m K : ℕ} (h : Fresh b v) (hm : 0 < m)
    (miss : ∀ t, m ∉ written t) (few : reports b v m ≤ K) :
    ∃ s < m, m < s + K ∧ 0 < R (b+s) v ∧ Mark b v m s := by
  obtain ⟨s,hs,e⟩ := mustMark h hm miss
  have hle : reports b v (s+1) ≤ reports b v m := reportsMono hs
  have g := e.2
  refine ⟨s,hs,by omega,?_,e⟩
  have f := e.1
  rw [reports] at g
  omega

theorem twoReports {b v m : ℕ} (h : Fresh b v) (hm : 1 < m)
    (miss : ∀ t, m ∉ written t) (few : reports b v m ≤ 2) :
    R b v = 1 ∧ R (b+(m-1)) v = 1 := by
  obtain ⟨s,hs,he,hR,_⟩ := delay h (by omega : 0 < m) miss few
  have a : reports b v 1 ≤ reports b v s := reportsMono (by omega)
  have d : reports b v (s+1) ≤ reports b v m := reportsMono hs
  rw [reports] at d
  simp [reports] at a
  rw [show m-1=s by omega]
  have := h.2
  omega

#print axioms mustMark
#print axioms delay
#print axioms twoReports
end OMA.S_oeis_a055190
