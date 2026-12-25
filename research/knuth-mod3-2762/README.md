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

## Primary input restrictions

Assume n >= 6 is the smallest number of inputs for which the claimed bound can be beaten, and take a minimum circuit at this n and residue r. All congruences below are modulo three. Work with essential gates only. Absorb negations, constants and unary gates into other gates. A binary gate depending on both inputs is either XOR up to complement or AND with input and output complements allowed. Every gate is used in the computation of the output. Whenever a restriction makes a gate constant, its immediate successors simplify to at most unary and can be removed too.

### Normalization and matching

If n+r=0 mod 3, the gap B(n,r)-B(n-1,r-b) for b=0 or 1 is two. Thus the aligned case cannot occur at all at the smallest n>=5 beating the conjecture. Any primary of fanout >=2 would save two gates on fixing it. If every primary has fanout one, the first gate compresses two primaries to one bit. Their three weight residues must remain distinguishable by choosing the other inputs, impossible. Identifying x=y=1-z as opposed to fixing one primary has gap three for all residue classes.

For either remaining residue class complement all inputs as necessary to give n+r=1 mod 3. Fixing a primary to 1 saves at most two gates and to 0 at most three. Thus every primary has fanout <=2, and a degree-two primary can touch a nonlinear gate only if 0 is controlling on that edge. It can touch at most one such gate. Otherwise the two gates become constants at 0 and must have just one common successor and no other successor, to avoid saving four (a direct chain with no other use of the earlier result contracts). But that common successor then computes a constant for x=0 and a binary function h(u,v) of the two other fanins for x=1. Compute h followed by a single gate with x instead of the three gates. Hence all nonlinear gates directly between two primaries form a matching of ANDs, up to output inversion. Both inputs must have a second use since the opposite controlling value would otherwise block sensitivity on an entire coordinate half-cube. Both second uses are XORs. In particular any bottom AND has just one successor, by the same saving count. To check the last point, two or more successors would mean both second uses must themselves be successors, since fixing either primary to zero may save only three gates. Hence exactly two successors, x XOR (xy) and y XOR (xy) up to complements, with no other use of x,y,xy. These identify 00 and 11, impossible. The sole successor cannot read x or y directly by contraction.

### Excluding two matched ANDs

Suppose two matched ANDs a=xy and b=zw have unique successors P and Q. For each leaf v write Gv for its other use, an XOR. Fixing one leaf from each pair to 0 must save fewer than six gates, since B(n,r)-B(n-2,r)=6.

If P=Q, deleting a,b,P also deletes any one successor S of P (P cannot be final since fixing these inputs leaves a nonconstant function). Choose one leaf from each pair avoiding Gv=S. This is possible since S consumes P and can read at most one leaf. At least one pair still offers both choices. Choose the two leaves so that their XOR gates are distinct: one gate cannot read three leaves. This saves six distinct gates, contradiction.

If P and Q differ, fixing the two leaves again deletes four gates a,b,P,Q. Exclude leaves whose Gv is P or Q. P can only exclude one of z,w, and Q can only exclude one of x,y, since a sole successor reading its gate's own leaf contracts. If either pair has both choices available, pick distinct XORs as before and save six. If only one choice per pair remains and their XORs differ, again save six. Otherwise after renaming we have P=xy XOR z, Q=zw XOR x and the remaining XOR is y XOR w, all up to complements. These three bits are the only exits and identify 0000 with 1111. The other n-4 inputs can complete either residue, contradiction.

### At most five primaries directly feed nonlinear gates

For a fanout-two primary x feeding a nonlinear gate A, write G for its XOR use. A has a successor since fixing x=0 leaves a nonconstant function. It must have some successor P other than G, since if G is the only successor the pair contracts. Select one primary x for each distinct such A, and mark three incoming ports on gates: x->A, x->G and A->P. Setting x=0 deletes those three distinct gates.

Every two selected primaries must mark a common gate: otherwise fixing both to zero saves six, impossible. All marked ports are distinct since the selected A gates are distinct and primaries are distinct. A gate has only two ports, so each selected triple can meet at most three others. Four triples would require every marked gate to have both ports marked. But the earliest selected nonlinear A has its other port unmarked: it cannot come from an earlier selected A, and a different selected primary's other direct mark goes to an XOR. So there are at most three selected A gates. At most one of them reads two primaries, as shown above. This accounts for at most four primaries of fanout two.

At most one fanout-one primary can feed a nonlinear gate directly. Indeed, that gate's other operand has to depend on all other primaries. If it omits one, choose an assignment making it controlling (it is nonconstant by minimality) and toggle the omitted variable to get an outside weight where the original primary matters. This is always possible because only one residue is insensitive. Two such fanout-one primaries would therefore require their gates to precede each other. Hence at least n-5 primaries feed only XOR gates (including XNOR). Written argument, no complete lower bound.

These are conditional mathematical reductions. They do not require a numerical claim about the first open input size. They leave the remaining circuit, including the entire nonlinear subcircuit after the initial XORs, unconstrained in many respects. There is no Lean proof of the full theorem here.

## Seven-input circuit search

Run seed.py to reconstruct the full-cost seeds. Compile cross.cpp separately with GCC and -O3 -std=c++17 -fopenmp. It deletes a gate and permits rewiring across block boundaries. For a gate being replaced, the two output truth tables obtained by pinning it to zero and one determine the distance for every candidate replacement. The solver also uses individual rewires and restarts. Repetition is allowed. In rec4 each end line lists the target residue, fewest errors, candidate count and the gate list. The six workers scored 176,779,030,555 candidates including repeats. The closest outputs for residues 0, 1 and 2 miss 5, 9 and 6 rows respectively after allowing free output inversion. No negative search result proves impossibility.

Run python3 package.py to independently replay all six final circuits on 128 rows. Run python3 layers.py to check the numerical gate gaps and a few auxiliary Boolean layer identities. These checks do not verify the circuit reductions themselves.
