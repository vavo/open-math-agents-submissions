import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Count
namespace OMA.S_oeis_a055180

/-- The next segment: each integer written so far, in order of first occurrence, followed by the
number of times it has been written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [x, xs.count x])

/-- The first term followed by the first n segments. -/
def stage : ℕ → List ℕ
  | 0 => [4]
  | n + 1 => stage n ++ nextSegment (stage n)

end OMA.S_oeis_a055180
