from verify import *
from pathlib import Path
p='''import Mathlib.Data.List.Basic
namespace Locked
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
abbrev Row := Nat × Nat × Nat × Nat
def tab : List Row := [
'''
p+=',\n'.join('  '+str((*x,c[i])) for i,x in enumerate(t))
p+=''']
def coord (v : Row) (i : Nat) := if i == 0 then v.1 else if i == 1 then v.2.1 else v.2.2.1
def col (v : Row) := v.2.2.2
def meet (v w : Row) : Bool :=
  v.1 == w.1 || v.2.1 == w.2.1 || v.2.2.1 == w.2.2.1
def proper (t : List Row) : Bool :=
  t.all fun v => t.all fun w => v == w || !(meet v w) || col v != col w
def uniqueRows : Bool := tab.all fun v =>
  (tab.filter fun w => v.1 == w.1 && v.2.1 == w.2.1 && v.2.2.1 == w.2.2.1).length == 1
def layers : Bool := (List.range 3).all fun i =>
  (List.range 10).all fun j => (tab.filter fun v => coord v i == j).length == 4
def exterior := tab.drop 4
def sees (v : Row) (a : Nat) :=
  (exterior.filter fun w => meet v w && col w == a).length
def locked : Bool := exterior.all fun v =>
  col v < 6 && (List.range 6).all fun i => i == col v || 0 < sees v i
def surround : Bool := (tab.take 4).all fun v =>
  (List.range 6).all fun i => sees v i == (if i < 3 then 0 else 2)
def fixed := tab.zipIdx.map fun (v,i) =>
  (v.1,v.2.1,v.2.2.1, if i == 3 then 0 else if [0,6,12,18,34,37].contains i then 5 - col v else col v)
theorem obstruction : tab.length = 40 ∧ uniqueRows = true ∧ layers = true ∧
    proper tab = true ∧ locked = true ∧ surround = true := by decide +kernel
theorem repaired : proper fixed = true ∧ (fixed.all fun v => col v < 6) = true := by
  decide +kernel
#print axioms obstruction
#print axioms repaired
end Locked
'''
Path('Locked.lean').write_text(p)
