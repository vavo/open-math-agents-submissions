# A352189 and simultaneous obstructions to a late composite

Partial proof only. Block.lean uses the root definitions, with smaller imports for Lean 4.33.1. Compile Block before Fallback. The two outputs are local axiom reports. No submission checker has run here.

Consider triples z,x,y from the sequence with r dividing x and y greater than m = r k. If m is missing, greed forces y coprime to z and m noncoprime to z. Thus a single fallback edge forces an earlier m. Otherwise take any triples where z is coprime to r and the selected z are pairwise coprime. Each gcd(k,z) is at least max(minFac k, minFac z), and their product divides k. A strict violation forces m to have appeared before the deadline. The deadline is the index of the last allowed y, in zero-based indexing.

For the finite illustration save https://oeis.org/A352187/b352187.txt as b352187.txt and run python3 certify.py. The program takes every composite between consecutive primes p and q with p at least 3 and present. It checks the preceding term is 2p, and uses its index as the inclusive deadline for y. For 6,819 composites a fallback works. For 787 one selected triple suffices, and for 1,098 two suffice. These counts describe the choices of this search, not minimal lengths. Every composite tested through 9928 passes, including 77 and 121. This script trusts the published terms and uses arithmetic in Python.

The missing theorem is an unconditional source of enough such comparisons (or another way to force the composite). Neither universal coverage nor a 2p debut for arbitrary p follows from the experiment.
