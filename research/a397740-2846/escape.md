# An integer-return criterion for the high tail

Write x_j for the zero-based heights and S_N for the first N heights summed. Use S_N ≤ C N, for example the bound in A400000 note 2733370. For integers r≥1 let F_N(r,T) count i<N for which the **first** j>i with x_j−x_i≥r(j−i) exists before N but satisfies j−i>T. Put f(r) = lim_{T→∞} limsup_{N→∞} F_N(r,T)/N. The limit exists by monotonicity.

Then the following are equivalent.

* The high tail is uniformly integrable, meaning lim_{K→∞} limsup_N ∑_{j<N,x_j≥K} x_j/N = 0.
* liminf_{r→∞} r f(r)=0, over integers only.

Necessity follows by counting starts for each endpoint. If j−i>T, then x_j≥rT and j can account for at most x_j/r starts. In fact f(r)=0 for every fixed r under uniform integrability.

For sufficiency suppose mass escapes. Take a subsequence N with K tending to infinity so heights H=x_j≥K have total at least βN for some β>0. By a diagonal subsequence all fixed-height frequencies converge to p_u. Then ∑ u p_u ≤ C by finite truncation.

## A positive-density covering by long rising views

For each target H≥K, trial t=⌊H/2⌋ sees more than H/2 sources. Drop distances d<H/8. The number of remaining incidences with source height U≥H is o(N) after ignoring a set of targets of total cost o(N). Indeed use the dyadic estimate of shell.note on each [A,2A), with g=⌊√A⌋, W=A² and m=⌈log₂ W⌉. For A≥16 the trial t is at most H−2g, so every view still qualifies. The sum over dyadic A>K/2 is O((N+S_N)log K/√K).

For each source i, let G_i be its distance to the next strictly higher roof, or N−i if none within the prefix. The number of remaining rising views from i is at most 1+log₂(8G_i). At a rising view the new slope (H−U)/d is positive and at most 8. It starts at least 1/G_i, since it dominates all earlier slopes out of i. Any later counted rising view at least doubles that slope by the half-height test. For fixed u, ∑_{i:x_i=u} G_i ≤ 2N. At most two intervals [i,i+G_i) with height u overlap at one time. Otherwise the third occurrence of u would see the first at full height but lose it one floor down, contrary to minimality and monotonicity. This also implies every word with all heights ≤u has length at most 3^(u+1)−1 by splitting at its at most two maxima.

Sources U≥B therefore account for at most
∑_{i:U≥B} (4+2log₂(U+1)+2G_i/(U+1)²) = o_B(N).
Here the first two summands use S_N ≤ C N and the last uses the twice-cover bound. Choose B≥1 large enough that this costs <βN/16. For U<B take L=3^B, so G_i≤L. Hence at least βN/4 retained incidences have d≤LH, with at most M=1+log₂(8L) per source.

Discard also any target in [8g,16g), g a dyadic power, with a preceding roof of height ≥4g within g. By City.lean their total height is bounded by ∑_{g>K/16}16(log₂ g+2)S_N/g = o(N), with the sum over powers of two. Each dropped target has at most H views at trial t by monotonicity. Thus at least βN/8 incidences remain, for all large N.

## Contracting the covering

For each remaining target j, the integer interval [j−LH,j) contains every one of its retained sources. Their union has cardinality at least βN/(8M). Fix r≥16. Shorten each to its rightmost ⌊H/(2r)⌋ sites. These are genuine prefix sites since j≥H by the fixed point rule. For K≥4r each shortened length is at least H/(4r). Select disjoint shortened intervals greedily in decreasing order of length. Associate each original interval with a selected interval that meets its shortened version and has at least that shortened length. For a selected interval of length l and right endpoint b, all the corresponding originals lie inside [b−(4rL+1)l,b+l). Thus the shortened union has at least βN/(48MLr) sites.

All starts in this union have a return at slope r by j because their heights are below 4g≤H/2 and their distances ≤H/(2r)≤g. Returns within T steps ending at heights in [r,D] cost at most ∑_{r≤u≤D} u count_N(u)/r. Higher endpoints cost at most T S_N/D. Taking N along the subsequence, then D→∞ for fixed T, gives
r f(r) ≥ β/(48ML) − ∑_{u≥r} u p_u.
This stays positive as r→∞.

This is a written reduction of the tail condition only. It neither proves return tightness nor gives the necessary bound on the averages of the truncated heights.
