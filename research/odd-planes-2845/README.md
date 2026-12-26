# Column lifts and odd plane projections

Partial research on [the open question](https://lefttosolve.com/p/all-even-point-sets-in-r3). Configurations and printed ordering from Table 1 and Section 6.2 of [arXiv 2610.38864](https://arxiv.org/abs/2610.38864). The vertical columns are arbitrary nonempty finite subsets of the real line. A nonsingular affine change of coordinates preserves the question.

For two parallel chords, see column.note and run python3 rank.py for exact ranks in the listed finite fields. For the integer base S8, Lean 4.33.1 checked the linear implication in Cert.lean assuming ten endpoint equalities. The derivation of the equalities from projection parity is on paper.

## More than two chords

Write each column's endpoints as c_i − w_i and c_i + w_i with w_i nonnegative. Subtract an affine function from the heights so the first three centers vanish. If every remaining coordinate is zero, the whole set lies in a plane. Otherwise use cones.py and ties.py to test necessary conditions. Run python3 ties.py for the first four integer bases in grids. No numeric tolerances are used.

For each oriented primitive planar direction, on each parallel line join consecutive base sites i to j, at distance k primitive steps. The maximum of (c_j − c_i + w_i + w_j)/k must be attained an even number of times. Indeed, no pair skipping an intermediate site can have a higher slope. At a maximizing slope a skipped site must have every height on that very tilted line, by comparing consecutive slopes. On every spatial line in this direction containing m points, exactly m−1 consecutive edges attain the maximum. Conversely each maximizing edge determines one such pair of endpoints uniquely. A generic normal killing that direction equates exactly the points on each such line. The difference from generic cardinality must be even.

The cone begins with free remaining centers and nonnegative half-widths. Double directions give equalities. For larger classes branch over pairs attaining the maximum and intersect their closed half-spaces. Rays carry supports of their positive slacks. The cut routine eliminates a free variable if possible, otherwise intersects edges of the pointed quotient by combining opposite-sign rays. A third extreme ray with support contained in their union rules out adjacency. If an odd number of forms attain the maximum on the whole cone, a solution lies on a face where a further form ties. Even ties give a necessary condition only. The recursion restarts on every smaller face. A nonempty output can still have extra ties or fail other projections.

S8, S10 and S10 prime yield no nonzero cone. S14 yields one ray. Run python3 shadow.py. At the 12 distinct values of −x+3y group all column heights by value. At the first contact under projection z−t(−x+3y), decreasing t from positive infinity, seven consecutive gaps close at t=1 in ray units. The count is 12 less 7, hence odd. The height sets need not fill the intervals.

## Reflection argument

Run python3 reflection.py to verify the exact chord incidences and connectivity in ratio.note and split.note. Read ratio.note for the common quotient argument, followed by split.note for the first contact argument covering S14, S16 and S18 without cone enumeration. These are written proofs. The search over endpoint cones alone was inconclusive for S16 and S18.

For clarity, the exponents in each quotient are compared by cross multiplication, so a claim about the upper exponent of F/G means max supp F minus max supp G, and likewise for lower exponents. A paired core is all sites except 5 and 8. The non-core sites have no reflected partner in the base. No claim about the parity of the number of sites on a general spatial line is necessary. All parity counts are losses of distinct values, a line with m points contributing m−1.
