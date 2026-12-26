# Two kinds of repeated slope records

Let i<j be a visible pair at full height. Set U=x_i, H=x_j and m=max over i<k<j of x_k, with empty maximum −1. The following two counts in the first N sites include collinear views.

* R counts U<H and m≥U. From i the positive slope reaches a new weak record after at least one previous nonnegative slope.
* F counts U>H and m>H. From j looking left the positive slope reaches a new weak record after at least one previous positive slope.

Let L be the number of weak height records scanning from the left and D the number of strict records scanning from the right. Then exactly

    S_N = 2N + R + F − L − D.

Indeed, split off pairs where U≤H and m<U. These are exactly the first following roofs of height ≥U, all visible, giving N−D. Split off pairs where U>H and m≤H. These are exactly the first preceding roofs strictly taller than H, giving N−L. No remaining pair can have U=H since three equal maxima on an interval are impossible. All others contribute to R or F. The total is S_N by the recurrence.

Each height contributes at most twice to L by the same three-maxima restriction, and at most once to D. Thus L+D ≤ 3B+2 S_N/B for each positive B by splitting at height B. With the linear bound from A400000 note 2733370, this is O(√N). The exact conjecture is equivalent to limsup (R+F)/N ≤ 1. The different conventions at zero slope matter.

The accompanying excess.py checks the identity on all 10000 prefixes of the OEIS b-file, given as its argument. It independently computes full visibility, without terminating after H views. The graph on these repeated pairs has many cycles. A simple forest argument fails already on (1,3), (1,15), (3,15) using zero-based indices. Nor can one charge every repeated slope to the shorter endpoint just once.

There is also an obstruction to finite-window potential proofs. By the A400000 translated-word lemma, each finite word occurs shifted up by any fixed nonnegative amount. Consequently for every clipping height K>3 there are arbitrarily long blocks identically K after clipping. No bounded potential can pay for the clipped sum minus three per site on every interval up to a constant. In particular any fixed-window state graph admitting all observed transitions must allow the constant K loop. Controlling the frequency of entering such expensive stretches from the initial prefix is essential. This does not preclude a potential with unbounded global state.
