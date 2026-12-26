# A319018, an interior barrier

Local Lean 4.33.1 with Mathlib. Compile Base, Barrier, Rim and Three in that order. Base contains the original definitions with narrow imports and the parent, parity and symmetry facts from @tibbar213's merged R1. The new lemmas are in the other three modules. See seal.note and two.note for their scope. This does not prove the full conjecture.

The small Python scripts inspect possible paths after suppressing cells touched by earlier births. The automaton uses time zero for the singleton. Run python3 verify.py for the finite checks. The exterior evolution is not assumed to follow this finite pattern.

Run python3 check_tiles.py for the finite parts of the arguments in layers.note, tile.note and spots.note. Read tile.note with low.note. The interior masks are periodic only through lag 9. These are written arguments with Python checks, separate from the conditional Lean results.

Shell.lean imports Rim and proves the conditional restart in shell.note. Run python3 wedge.py to compare the resulting gate against the full evolution. See trace.cpp for a separate test of ancestor clustering in the octant, through t=32768. For odd m, q a power of two and t=mq+s, each row gives q, m, s, count at t, max distance of an ancestor at mq from the q-grid, and one descendant attaining it when positive. Output is in trace.txt. At s=q, 508 of 1023 cases exceed distance 6. The grid.cpp exploratory program has extra padding for final-tick neighbors compared to the original run. The trace data use that padding throughout. The last row of the original grid run is discarded.

The fixed strip result in strips.note uses strips.cpp and receiptS. Compile with g++ -O3 -std=c++17 -fopenmp, keeping assertions enabled. The Python versions scale.py and diag.py are for small widths. The formula in family.note is a conjecture. Run python3 family.py and python3 drop.py for exact finite checks.
