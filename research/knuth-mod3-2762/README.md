# Two-wire cuts in binary MOD3 circuits

[Knuth's question, equation (2) of Kulikov, Pechenev and Slezkin](https://arxiv.org/abs/2102.12579) concerns the gate count over all binary Boolean functions. The result below rules out a class of potential improvements. The general question remains open.

## General two-wire cut theorem
 In a smallest-n counterexample beating B(n,r)=3n-5-[n+r=0] (residues mod 3), no k inputs, 3<=k<=n-2, can be processed independently and passed to the remaining circuit by just two bits. This includes arbitrary gates and fanout downstream. Negating an input of a gate is free by changing its truth table.

Proof. Say b gates form this encoder. Each weight residue must have a disjoint, nonempty set of two-bit codes: the other n-k inputs can complete any given residue to the target. Whenever two residues D-1,D+1 have singleton codes, append one fresh bit x to this encoder and test for total residue D-1. This requires exactly the first of those codes if x=0, and the second if x=1. If the two corners are adjacent we can do that in t=2 gates (check the varying bit against x, then AND with the common-bit condition). For opposite corners t=3 suffices (two checks against x, then AND). All other codes are rejected. By minimality at k+1,
 b >= 3k-2-[k+D=0]-t.

If one residue D has two codes, use the bound for that D. Replace the block by two fresh bits z,w, feeding codes for the old residue z+w+D-1 into the unchanged downstream circuit. Send 00 and 11 to the singleton codes for D-1 and D+1, and 01,10 to the two codes for D. Opposite singleton corners cost h=0 (wire permutation and complements). Adjacent singleton corners cost h=1 (the coordinate shared by both is parity up to complement, the other can be z up to complement by choosing the order of the doubleton codes). Hence b-h >= 3k-5-[k+D=0].

If each residue has one code, there are two choices of adjacent singleton pair. At least one gives k+D nonzero, so b>=3k-4. For the replacement now choose D=-k and compute both bits by arbitrary binary gates h=2. This gives the same bound.

The smaller circuit on n-k+2 inputs tests r'=r-D+1. Its lower bound plus b-h is at least B(n,r): [k+D=0]+[n+r-k-D=0] <= 1+[n+r=0]. Contradiction. I checked all 60 labeled code assignments over all residue classes separately. This is written reasoning, not Lean. Any counterexample search assuming disjoint two-wire compression of even one triple can only work when a smaller counterexample already exists.

Run `python3 verify.py` to check all code layouts, terminal tests and gate inequalities. The cases for k=3..8 and n-k=2..7 repeat each combination of residues twice in each dimension. The difference of the bounds only depends on those residues. The strict three-code case uses D=-k for replacement even when another D gives the best lower bound on the encoder.

## Independent small-size enumeration

Exhaustive computational exclusion of two independent two-wire encoders for n=7 (3+4) and n=8 (4+4). Each block of k inputs is computed separately and passes only two signals to an arbitrary terminal circuit, no other inputs or shared gates. No such circuit beats 3n-5-[(n+r)%3=0]. Not Lean.

Each of the three residues in a block must have a disjoint nonempty set of two-bit codes, since the other block can complete any one of them to the requested sum. Each wire therefore separates two entire residues: if the four codes split 2,1,1, either the two singleton codes disagree on this wire or the doubleton differs from both. The same property is immediate if only three codes occur.

Enumerating all reduced acyclic gates up to 4 gates for k=3 and 7 for k=4 gives, up to swapping and complementing wires, just one class in each case, only at the maximum budget. For k=3 the doubled residue is 0 and for k=4 it is 2, in both cases on adjacent corners. Enumeration details: order fanins, normalize output negations into subsequent gates, allowing XOR and the four ANDs with complemented or uncomplemented inputs. Remove constants, projections and duplicates modulo negation. By permuting inputs the first gate uses 0,1. Order gates by (larger fanin index, smaller index, operation): greedily taking the least available gate works since newly available gates have larger maximum fanin. Keep every possible earlier output with the separation property. With t gates left there can be at most t+2 unused gate outputs.

The terminal truth table on four bits is fully determined except on unused codes. Enumerate all circuits up to four gates on these bits and allow all fillings of those unused entries. If both sides have the cheapest codes the minimum terminal cost is at least 4 for (n+r)%3=0 and at least 5 otherwise. Allow one side arbitrary disjoint nonempty codes at one extra gate: at least 4 terminal gates. Allow both at two extra gates: at least 3. Adding the baseline 3n-10 proves the stated restricted result.

Compile codes3.cpp, codes.cpp and terminal.cpp separately with a C++17 compiler and optimization enabled. Their reference outputs are enc3, enc4 and term.log. A hexadecimal code has one digit per residue, from zero to two. Each digit is a bitmask for the four bit pairs in order 11,10,01,00. Gate tags 0 through 3 are AND with input complements specified by the tag bits, and 4 denotes XOR.

## Search logs

The heuristic searches below do not contribute to the proof. They were started before the general cut argument. Compile combine.cpp and wide.cpp separately with GCC and `-O3 -std=c++17 -fopenmp`. The first search used triple encoders and the second included two-bit half adders. The search may complement the last result by changing its truth table. Each `end` line gives block count, target residue, terminal gate budget, minimum error count, number of mutations tried and the best gates. Gates are triples in the order first input, second input, tag. The full input domain is checked by truth table in each search. The two successful execution receipts are received1 and terminal3. No exact match was found. An earlier 64-bit implementation terminated with exit 134 on a 72-row domain and is excluded.
