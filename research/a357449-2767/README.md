# A357449 record jumps and first absent words

Lean 4.33.1 results with the exact definitions, standard axioms. Write M_i=max of the terms strictly before i. If 0<i<j and a(j)+M_j<a(i)+M_i, then a(j)+M_j-M_i occurs strictly before i. Indeed the later word was already absent before i because the text grows by appending. Its translated offset is positive and beats the greedy choice unless already used. Thus terms decrease only across a change of maximum. In particular if i sets a record by g and M_j=a(i), any later a(j)<M_i on that plateau requires a(j)+g used before i.
A different sufficient condition (viaFront): for every positive m, at some positive time n the first integer above M_n with absent binary string is M_n+m. This ignores whether the offset was used. If m is still unused, all smaller choices are blocked and m is chosen immediately. The Lean proof includes existence, positivity and injectivity. Unconditional coverage of offsets remains open.
Computation only: the bitset search reached index 3000000 with maximum 3064037 and first unused 2884546. At record arrivals alone, all offsets 1..648 already appeared as first absent offsets by the first crossing of 2097152. The first 100000 terms have 26 fixed points counting index zero.

[Lift.lean](Lift.lean) uses the upstream statement definitions with focused imports. [Axiom checks](Lift.out). The root conjecture is open.

Build [walk.cpp](walk.cpp) with g++ -O3 -std=c++17. Every appended bit updates all positive suffix values up to 24 bits, so the table stores exactly the infixes in range. The displaced bitset scan tests the conjunction of unused and absent. Its cursor resets whenever the maximum changes. Within a constant maximum, used and present sets only grow. The recorded run ends before any maximum reaches half the table capacity. The column covered gives the consecutive offsets starting at one observed as first absent just after a record, without filtering by prior use. The dyad lines stop at the last power of two crossed. [Output](walk.out).

## Repeated sums

A357449 new Lean results replay, omission and viaSurvival. Let M_i denote the maximum strictly before i, S_i=a(i)+M_i, W_i the concatenation strictly before i. Suppose 0<i≤j and S_i=M_j+m with m the least positive integer not yet used before j. Then a(j)>m iff some k in [i,j) closes a nontrivial crossing: bin(S_i) splits as a nonempty suffix of W_k followed by a nonempty prefix of bin(a(k)). Indeed the word is absent at i. No single newly appended term can host the whole word since its value is at most M_j<S_i. Thus the first appearance must cross such a boundary. Conversely a crossing forces rejection.
Consequently if the least permanent omission is m, beyond a finite threshold every such equality forces a crossing. It suffices for surjectivity to find at arbitrarily late j, for each fixed m, a selected sum S_i=M_j+m surviving with no crossing, without any prior-use condition on m.
Finite evidence only. For j immediately after a record, count hits with i<j-1 and W_j still avoiding the word. Through index three million each m in 1..128 has at least 21 such hits. All Lean results use only the standard axioms. The frequency assertion for arbitrary offsets remains unproved.

[Trace.lean](Trace.lean) imports the compiled Lift module. [Axiom output](Trace.out). Build [reuse.cpp](reuse.cpp) with the same flags as walk.cpp. The [event rows](reuse.out) give the offset, absent words after records, the subset with an earlier selected sum, all equalities with earlier selected sums, and a separate count of still-absent sums crossed by jumps. The fourth column counts the surviving equalities used here.

## Even record jumps

[Half.lean](Half.lean) proves that if the new maximum is the old maximum M plus 2h, for h positive, then the word for M+h cannot be followed anywhere by zero in the old text. If the word itself is absent then h already occurred and is precisely the first absent offset. More generally a single absent word for M+t limits the next value to M+2t, since any larger choice would skip the fresh offset M+2t with absent doubled word. [Axiom check](Half.out).

The [half-jump calculation](halves.cpp) found 496 jumps of size 34 up to index 3000000, but none with the parent word absent. The conditional criterion misses offset 17 through that index. The parent word need not be absent just because its zero extension is absent. [Counts](halves.out).

## Coverage at record departures

A stronger criterion needs only one witness per positive m. At a departure i (a(i)>M_i, with M_i the prior maximum), every absent binary word for M_i+m with 0<m≤M_i certifies m was already selected. This holds even if many smaller offsets are absent. The pod checked every offset 1..8192 this way by index 54076, versus 648 consecutive offsets with the first-absent restriction through the crossing of 2097152. Finite evidence only.
Lean sweep lemma: let [L,R] be a contiguous interval of absent integers' binary words at departure j, 0<i≤j. For 0<m≤M_i, M_i+m≤R and L≤M_j+m, if each peak increment from i up to j has size ≤R-L+1 then m has been used by j. More sharply, if m is still unused there must be i≤k<j with M_k+m<L and a(k)+m>R and M_k+a(k)≤2L. That last constraint is by the absent doubled word 2L. Thus a single jump must cross the entire translated interval and its midpoint cannot exceed L. No need to know the exact contents at any earlier time.

[Sweep.lean](Sweep.lean) imports Half. The [axiom output](Sweep.out) is from Lean 4.33.1. [depart.cpp](depart.cpp) scans each departure at a new maximum, testing all positive offsets up to the lesser of the prior maximum and 8192. In [the output](depart.out), certified is the largest initial interval witnessed so far, capped at 8192. Prior counts only cases when the offset was selected strictly before the preceding record. The calculation is independent of the Lean proofs.
