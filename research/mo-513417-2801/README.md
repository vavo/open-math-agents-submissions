# MO 513417

Research only. The question asks for the global support minimum in the group ring. A restricted computation does not resolve it.

Run g++ -O3 -std=c++17 -fopenmp on the C++ files. These are independent programs. The first one enumerates the half lattice x+y+z even, each coordinate between zero and three. The second extends the sieve to length five and both corner parities via three projections. The four labels are 0,1,2,3 for xy parities 00,11,01,10. The first label has orientation +++, the others fix the first, second or third axis respectively and negate both remaining axes. The determinant of the matrix in the reduction tree is invariant under each such orientation, so a monomial determinant must equal 1. Substitution of nonzero field elements gives necessary conditions. No assertion about the size of an inverse is used.

A box not based at the origin may have odd parity instead of even. Translating all exponents changes products in the determinant by a common factor of 1, and relabeling the four components by xor permutes columns. Projecting onto a coordinate plane means setting the missing variable to 1, i.e. reducing each line sum mod 2. Each plane must pass the same determinant tests. The three projections must agree on each axis within every label. Place the first plane on the lowest possible third coordinate per label, then correct the second on the first-coordinate base slice, then the third by rectangles across the second-coordinate base slice. The residual space per label consists of boxes with all line sums zero, with a basis of eight-corner toggles anchored at the three base slices. Every nonbase entry occurs in exactly its own toggle. Once these are zero the others are forced.

Use octets.cpp (job 1), cubefix.cpp (job 5) and sixfix.cpp (job 6). The second plane yz requires toggling the z base copy at fixed y. Jobs 2–4 are superseded. Job 2 failed compilation and 3–4 had the lift error. All six receipts are retained. The first direct search does not use the lifting step.

The six-wide search adds an axis prefilter and sorts per-class lifts by weight. See box.note for the counts and derivation. Run python3 audit.py in the same folder to verify all final source digests, inclusion of [Gardam Theorem A](https://arxiv.org/abs/2102.11818), and both inverse identities by group convolution for each of the 216 surviving supports. The scripts run on CPU. No proof of global minimality is claimed.

## Width and products

The written reduction width.note yields a width condition in three coordinate directions. Width.lean checks the determinant degree step for an ordinary polynomial matrix over an integral domain after clearing negative powers. The conversion and the parity argument are on paper. intrinsic.cpp (job 7) enumerates all intrinsic widths through five without restricting gaps between sign classes. See intrinsic.note.

For the product construction, products.py imports the audit and writes the 48 representatives to double. The same table is included as input inside multiply.cpp (job 8). See product.note for the finite restriction on the connecting element. This cannot exclude units that have no such factorization.

See [Localization.md](Localization.md) for the written one-sided bound. It remains much too large for exhaustive search.
