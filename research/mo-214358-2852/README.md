# MO 214358 and earlier visits in bad Laver tables

This is work toward the first question in https://mathoverflow.net/questions/214358. The liminf is unresolved. No complete solution or official verdict is claimed.

Use Lean 4.33.1 with Mathlib. Compile Visit.lean then Orbit.lean. The former takes the definition IsBadLaver directly from the root and uses a smaller import. Both .out files are local axiom reports.

Fix a column value v and consider every row x<v that reaches v. The last such row is v-1. From any earlier row take the entry u immediately preceding a visit to v. It cannot be n because that would send x back to x+1. Thus x<u<v, and u reaches v at column x+1. Choosing the first such visit for each nonroot row gives an increasing parent map to v-1. The proof does not require a unique choice.

The last edge into v-1 comes from some b between x and v-2. Row b visits v-1 and (v-1)*(b+1) = v = (v-1)*1. A row repeating at two positions must reach n at their difference. In fact the row iterates the map t ↦ t*(u+1) starting at n, and every point in that orbit returns to n by strict growth away from n. This proves gate_top, including the exact restriction (v-1)*b = n.

The finite probes build only the increasing section of each row through the first n. The next entry after n is the first one again. Compile traffic.cpp with C++17 and supply the sizes in traffic.txt to collect visit counts. The ratio miss/n counts unused transition slots divided by n, so it can exceed one. Compile adjacent.cpp with OpenMP for odd-size searches for consecutive long periods. The latter checks odd n from 5 through 139999 in blocks of 5000 sizes, stopping after a block with a pair of periods both above 32. Neither probe is an asymptotic bound.
