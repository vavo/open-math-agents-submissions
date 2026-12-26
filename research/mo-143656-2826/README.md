# MO 143656, restricted coloring methods

The six-color question remains open in this work. See scope.md for the precise target. The ring in ring.note and repair.note excludes two fixed-palette procedures. The 40-vertex example in Locked.lean is an obstruction to moves that only recolor one vertex or move the hole by a single swap. See locked.note for the argument. Color 6 represents the unique uncolored vertex. All remaining colors are zero based.

Compile freeze.cpp with C++17 to generate an exterior, or use the included ext. Run python3 verify.py to check the data and list switches. For the saved ext, python3 make.py produces Locked.lean. Check it with Lean 4.33.1 and the corresponding Mathlib. The two finite checks have no axiom dependencies. These are research notes only.

## Extending the single-hole argument

The hypotheses and counting proof are given in count.note. Compile Counting.lean then Bound.lean with the first directory in LEAN_PATH. Ports.choices checks the combinatorial conclusion from the edge bounds, cover and absence of a common neighbor. The conversion from layers to those conditions is a paper argument.

The C++17 program ports.cpp uses the initial ext. Compile with OpenMP and run with eight available threads. Each line in receiptP starting with R gives the restart, final score, and 36 four-digit records recording three coordinates and the vertex color. Thread scheduling can change the order. Python 3 auditp.py independently computes the missing exterior colors and available separated pairs for the 48 results.

Run python3 relays.py to reproduce the 88-vertex example, verify all three partitions and check every two-color switch from all 24 central arrangements. In relayrows each line lists three coordinates then a partial and an unrestricted color. The switch sequence in relaylog uses zero-based indices. The fresh instance shows the distinct-port hypothesis matters. It does not give a counterexample to six-colorability.

## Opposite links

Opposite.lean proves the exact abstract criterion for four sets of three labels. See opposite.note for its application. Run python3 locktest.py to test the 88-vertex example after allowing the preliminary permutations. Run python3 full.py to generate the 484-vertex construction and a separate proper coloring. The last two columns of fullrows use the same convention as relayrows. The connectivity argument in finalports.note applies to all initial permutations, and does not rule out more general recolorings.
