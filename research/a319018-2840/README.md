# A319018, an interior barrier

Local Lean 4.33.1 with Mathlib. Compile Base, Barrier, Rim and Three in that order. Base contains the original definitions with narrow imports and the parent, parity and symmetry facts from @tibbar213's merged R1. The new lemmas are in the other three modules. See seal.note and two.note for their scope. This does not prove the full conjecture.

The small Python scripts inspect possible paths after suppressing cells touched by earlier births. The automaton uses time zero for the singleton. Run python3 verify.py for the finite checks. The exterior evolution is not assumed to follow this finite pattern.

Run python3 check_tiles.py for the finite parts of the arguments in layers.note, tile.note and spots.note. Read tile.note with low.note. The interior masks are periodic only through lag 9. These are written arguments with Python checks, separate from the conditional Lean results.
