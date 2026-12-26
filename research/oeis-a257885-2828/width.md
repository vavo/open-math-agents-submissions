# A constraint on the size of the fluctuations in A257885

Written proof. The finite even-index estimate in Interior.lean is kernel checked. The argument below also handles odd indices and includes an asymptotic step outside that file.

Let x₀=a≥0, y₀=d and write xⱼ−xⱼ₋₁=yⱼ. The walk cannot have
| |yⱼ| − j/2 | bounded. More generally if only finitely many nonzero signed steps are permanently absent, then | |yⱼ| − j/2 | cannot be o(√j).

Suppose first that the deviations are bounded by B, enlarging B for the initial segment. In [1,⌈n/2+B⌉] take separate copies for positive and negative magnitudes. All nonzero y₀,…,yₙ lie in these lists with no repeats. There are at most 2B+2 holes because at most one y is zero. In particular the set of permanently missing signs is finite, since any finite subset of it is counted for all large n.

Now assume the weaker o(√j) bound and finitely many permanently missing signs. There are numbers bₙ≥1 with bₙ=o(√n) such that all magnitudes through n are at most n/2+bₙ, and all later ones exceed n/2−bₙ. Indeed take the maximum of 1, the largest deviation through n, and √n times the supremum of deviation divided by √j over j>n. For large n the lower bound j/2−bₙ√(j/n) is strictly increasing for j≥n.

Repeat the count with bₙ in place of B. Apart from the fixed permanent holes, all O(bₙ) holes are n/2+O(bₙ). Subtracting the sums of the two lists cancels the full intervals, so d+xₙ−a is an integer multiple of n/2 plus O(1+bₙ²). Thus xₙ=kₙ n/2+o(n) for integers kₙ.

Let mₙ be the least positive vertex still unvisited after xₙ. Then xₙ≤mₙ+n/2+o(n). Otherwise if xₙ−mₙ>n/2+max(bₙ,bₙ₊₁)+1, the move to mₙ is available by the earlier magnitude bound, so xₙ₊₁≤mₙ by greediness, impossible by the same bound for step n+1. Since mₙ≤n+2 we have 0≤kₙ≤3 eventually.

If kₙ=3 for arbitrarily large n, take such an n. Then mₙ≥n−o(n). Throughout n<j≤1.1n every xⱼ is at least this large. Consequently kⱼ is 2 or 3 there, and adjacent labels differ because |yⱼ|=j/2+o(j). Thus half the labels up to rounding are 3. At the last such index l, mₗ≥l−o(l). However at least n/20−O(1) of the first l+1 distinct vertices are above 1.1n, so there are too few left to cover every positive integer below mₗ.

Therefore xⱼ≤j+o(j) eventually. Among the first n+1 vertices at most o(n) positive integers ≤n are missing, by injectivity. But for n<j≤1.1n every disjoint consecutive pair has a vertex below n since both vertices are at most 1.1n+o(n) and the jump is at least n/2−o(n). This requires at least n/20−O(1) distinct unused small vertices, again impossible.

This eliminates a regularity ansatz. It does not establish that either sign is permanently missing.
