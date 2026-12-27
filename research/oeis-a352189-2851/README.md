# A352189 and simultaneous obstructions to a late composite

Partial proof only. Block.lean uses the root definitions, with smaller imports for Lean 4.33.1. Compile Block before Fallback. The two outputs are local axiom reports. No submission checker has run here.

Consider triples z,x,y from the sequence with r dividing x and y greater than m = r k. If m is missing, greed forces y coprime to z and m noncoprime to z. Thus a single fallback edge forces an earlier m. Otherwise take any triples where z is coprime to r and the selected z are pairwise coprime. Each gcd(k,z) is at least max(minFac k, minFac z), and their product divides k. A strict violation forces m to have appeared before the deadline. The deadline is the index of the last allowed y, in zero-based indexing.

For the finite illustration save https://oeis.org/A352187/b352187.txt as b352187.txt and run python3 certify.py. The program takes every composite between consecutive primes p and q with p at least 3 and present. It checks the preceding term is 2p, and uses its index as the inclusive deadline for y. For 6,819 composites a fallback works. For 787 one selected triple suffices, and for 1,098 two suffice. These counts describe the choices of this search, not minimal lengths. Every composite tested through 9928 passes, including 77 and 121. This script trusts the published terms and uses arithmetic in Python.

The missing theorem is an unconditional source of enough such comparisons (or another way to force the composite). Neither universal coverage nor a 2p debut for arbitrary p follows from the experiment.

## The previous prime and the number of available exits

Exit.lean and Count.lean import Block. Consider a first late composite m above prime p. Let s precede p. All positive values below p have appeared by s. Indeed earlier primes have appeared, and a smaller composite below p had a prime deadline no later than s. Suppose the entry after s is rs for a prime r < p dividing m, and s does not divide m. Then m itself is eligible at this step. The next entry must be coprime to s and share r, hence is composite and cannot equal p. If that entry precedes the deadline with m still missing, it must be a multiple of r strictly between p and m, so p+r < m. This rules out the first such multiple. The precise hypotheses are in gap_exit.

This extends to any family of triples z,x,y where r divides x, x divides rz and z is coprime to m. These steps consume distinct multiples of r below m. A lower bound b is available if all positive r-multiples through b were used before each y. In capacity the number of these steps is bounded by the number of r-multiples in (b,m). The proof needs only the greedy rule.

Run python3 slots.py after obtaining the same b-file. This probes the first-late-composite condition with b one less than the prime following a previous prime seen by z. It scans backwards up to about 120 prime positions, stopping on the first older qualifying edge. Over 8,699 candidates from p=11, the prime-z version finds a violation for 1,219, and the general version for 2,828. The first counter field is the least prime factor capped at 5. These are tests on observed prefixes under the hypothetical missing condition. They do not prove the required exit frequency, and a larger search with the same criterion alone will not prove the root.

## A lower bound on the successor

Cliff.lean proves that if x divisible by q is followed by q*u, every prime t<u must divide a term no later than x. For if t is new, q*t would be available. Greedy choice forces q*u coprime to the blocker but q*t not coprime to it, contradicting novelty of t.

For a possible first late m, the lemma outlet explicitly assumes that the earlier divisibility by t implies all values through u have occurred by q*u. The intended t is the last prime below a composite u. One must account for the prime itself when moving from divisibility to first occurrence. If m shares a factor with q*u, and x is coprime to m, the next term y must lie strictly between u and m and share a factor with u but none with q. For m=u+3 and q=2, the lemma narrow makes this impossible.

Run python3 orientation.py on the same data. For odd m divisible by 3, u=m-3. Of 1,653 cases from p=11, u is above p for 1,047. In 460 more the coprimality check at 2p fails for 2u. Of the remaining 146, 113 entered from an odd predecessor, 12 from an even one sharing m, and only 21 from a clean even predecessor. The last assertion about the following index in the script is an observation on the data, not an assumption proved for every prefix.
