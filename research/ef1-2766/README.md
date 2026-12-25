# Three-agent maximal EF1 under conflicts

[Small.lean](Small.lean) proves the exact conclusion from the upstream definitions when the independence number of the graph is at most two, with any finite number of goods and arbitrary nonnegative real values. Choose distinct initial goods maximizing the sum of individual values. Each agent prefers their pick weakly to every unpicked good. Extend without moving those goods until maximal. Removing any other bundle's original pick leaves at most one unpicked good, so EF1 holds. Theorem withPicks gives a more general sufficient bound on the value of compatible leftovers. [Axiom output](Small.out) uses Lean 4.33.1.

## Five goods

Written proof for m=5, including distinct valuations. Let agents choose one favourite remaining good each, in order. Each prefers their own pick weakly to either leftover x,y. If x,y can be attached to distinct admissible picks, do that. A leftover with no admissible pick is already blocked forever. If both can be attached only to the same pick and conflict with each other, add one. In all these cases EF1 follows by dropping the initial pick of any pair.
Otherwise name the picks a,b,c by ROLE, not order. Both x,y conflict with a and b, neither conflicts with c, and x,y do not conflict. First try a | b | cxy. If this fails, rename so a's picker i envies cxy after every single removal. Thus i values xy more than a.
If a,b conflict, use a | cx | y omitting b (blocked by all three). Give a to i, let one of the others take their preferred singleton from x,y, and give the remaining good with c to the last agent. If c conflicts with both a,b, use x | y | c omitting a,b.
Remaining case: a,b compatible, c compatible with at least one. Give xy to i. Let j,k be the pickers of b,c respectively. If k values c at least min(a,b) in k's values, use ab for j and c for k. Else k values both a,b more than c. If a,c compatible use b for j and ac for k. If only b,c compatible use bc for j and a for k. In each choice j has b and k has at least the value of c, so both cover a trimmed xy. Crucially in the latter two choices k must have picked LAST, since k strictly prefers both other picks to c. So i and j each value their own pick at least as much as c. They can drop the partner of c from any pair containing it. In the ab choice i can drop b. This proves the five-good case. For fewer goods one can use the initial-pick argument directly.

## Finite searches

Build the C++ files with C++17 and OpenMP. These are computational results. The unrestricted conjecture remains open.

For any fixed additive profile, a maximal EF1 allocation for a graph remains maximal EF1 under the addition of conflicts, unless a pair internal to one of its bundles becomes an edge. The unallocated vertices are already blocked. Branch on the first such internal edge and exclude earlier choices. This covers every supergraph once in that branch partition.

[cover.cpp](cover.cpp) tries fixed values and ordinal conditions. A HIT under mode 1 concerns prefix constraints only. [binary.cpp](binary.cpp) applies the same branching to every binary valuation profile at 5 through 8 goods, up to permuting goods and agents. Goods have 8 possible value vectors. Sort them, retain a minimal encoding under the six row permutations, and check all graphs on those labeled goods. The completed run in [binary.out](binary.out) covers 190, 386, 734 and 1324 profile representatives respectively with no limit or counterexample.
