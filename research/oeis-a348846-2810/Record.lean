import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Induction

namespace MarkRecord

inductive Event where
  | ordinary
  | special
  | incoming
  | skip

open Event

def step (b : ℤ) : Event → ℤ
  | ordinary => if b = 0 then 1 else b - 1
  | special => max 1 b
  | incoming => b + 1
  | skip => b

structure Scan where
  d : ℤ
  peak : ℤ
  anchor : ℤ

def scan (v : Scan) : Event → Scan
  | ordinary => ⟨v.d + 1, max v.peak (v.d+1), v.anchor⟩
  | special => ⟨v.d, v.peak, if v.d = v.peak then v.d - 1 else v.anchor⟩
  | incoming => ⟨v.d-1, v.peak, v.anchor⟩
  | skip => v

def pending (v : Scan) := v.peak - v.d + (v.peak - v.anchor) % 2

theorem update (v : Scan) (h : v.d ≤ v.peak) (e : Event) :
    (scan v e).d ≤ (scan v e).peak ∧ pending (scan v e) = step (pending v) e := by
  cases e <;> try exact ⟨h,rfl⟩
  all_goals
    simp only [scan, step, pending]
    try split_ifs
    all_goals omega

def init : Scan := ⟨0,0,0⟩

theorem invariant (l : List Event) :
    (l.foldl scan init).d ≤ (l.foldl scan init).peak ∧
    pending (l.foldl scan init) = l.foldl step 0 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by decide, rfl⟩
  | append_singleton l a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [← ih.2]
    exact update _ ih.1 a

theorem empty (l : List Event) :
    let v := l.foldl scan init
    l.foldl step 0 = 0 ↔ v.d = v.peak ∧ (v.peak - v.anchor) % 2 = 0 := by
  have h := invariant l
  rw [← h.2]
  unfold pending
  dsimp
  omega

#print axioms empty
end MarkRecord
