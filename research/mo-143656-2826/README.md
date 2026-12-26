# MO 143656, restricted coloring methods

The six-color question remains open in this work. See scope.md for the precise target. The ring in ring.note and repair.note excludes two fixed-palette procedures. The 40-vertex example in Locked.lean is an obstruction to moves that only recolor one vertex or move the hole by a single swap. See locked.note for the argument. Color 6 represents the unique uncolored vertex. All remaining colors are zero based.

Compile freeze.cpp with C++17 to generate an exterior, or use the included ext. Run python3 verify.py to check the data and list switches. For the saved ext, python3 make.py produces Locked.lean. Check it with Lean 4.33.1 and the corresponding Mathlib. The two finite checks have no axiom dependencies. These are research notes only.
