# MO 501564 — simultaneous Pell obstruction

[Original question](https://mathoverflow.net/questions/501564). The general polynomial problem remains open.

Lean 4.33.1, Mathlib. Compile Barrier.lean before Two.lean. The two .out files record the axiom checks. In the search for a definition with just two integer witnesses, each assertion being tested has form X² − D(n) Y² = 1. See paper.note for the construction.

PellBarrier.simultaneous gives a common input killing every nontrivial residue test for any finite list of linear discriminants with slopes in two positive integer square classes. Use p and q equal to the two squarefree parts. The index types may be empty. Enlarging the modulus by a positive multiple gives arbitrarily large such inputs. No claim is made for three or more square classes, or for unrelated polynomial families.
