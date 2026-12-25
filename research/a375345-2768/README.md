# A375345 and repeated factors of the gcd increments

For n≥2 and 0≤i<n-1 let r=n-1-i, gᵢ=gcd(b(n,i),r) and Tᵢ=b(n,i)+r. Initially T₀=2n-1, and the output is Tₙ₋₁. Since gᵢ divides Tᵢ and Tᵢ₊₁=Tᵢ+gᵢ-1, the total stays odd.

[Packing.lean](Packing.lean) uses the exact upstream definitions and focused imports. Any common divisor p>1 of gᵢ and gⱼ, i<j, forces j-i≥p and Tⱼ-Tᵢ₊₁≥p+1. In particular, it costs at least 2p of total growth to reuse p. Neither inequality can be strengthened in general. Both inequalities are tight for n=160. The jump sizes 11,7,5,3,11 at countdowns 154,147,145,144,143 start at total 319. The second 11 occurs at total 341.

[Barrier.lean](Barrier.lean) shows that if all increments in a segment divide B, a total starting strictly below B stays strictly below it. For a segment of positive gain D choose the first multiple of D strictly above the starting total. Some increment does not divide D. In particular two consecutive identical blocks with a nonunit increment are impossible. Even after deleting all unit increments, a repeated block would shift each jumped total by D, which is divisible by every repeated increment, a contradiction. The last deletion observation is a paper corollary. There is no general bound here on the length over a growing alphabet.

[Computational search](pack.cpp) over 2≤n≤16,000,000. At a given T the next nonunit jump occurs at the largest remaining multiple of any prime divisor of T. The output reports records for the ratio of the output to the last jump clock (n if none), normalized gain from repeated factors and number of jumps. The pair counts stop scanning older factors once the full current gcd is accounted for. The search found no composite. These data and the Lean lemmas do not prove universal primality.

## The slope-five window

[Slope.lean](Slope.lean) proves that a composite output requires a last nonunit step with T > 5r. If p is the smallest prime divisor of the output A, no remaining clock after this last jump can reach p. Also p cannot equal the jump clock r because the jump divides A+1. Thus r<p. For p≥5, A≥p² contradicts A≤6r−1. The exceptional small cases are eliminated in Lean.

[Window.lean](Window.lean) proves that the first state with T≥5r has T≤5r+4. At a previous state with T<5r the positive difference is a multiple of the jump, so even after adding g−1 the total remains below 5r until r ticks down. Every counterexample must therefore encounter a composite T in this five-value window. The stronger conjecture that the window total is always prime implies the root.

The CPU run [slope.cpp](slope.cpp) checked the phase at each nonunit jump and both denominator congruences on consecutive jumps through 16 million rows. Only seven jumps reached T≥3r, all in rows 5, 18, 32 and 92. None reached T≥5r. The log prints the first event per new record row in each integer slope bin and the final counts for bins 3 through 8. The first step in the log is indexed 0. The output is finite evidence.

## Reverse search and a necessary small divisor

DONE: Lean 4.33.1 Incoming.lean. If a state with countdown r has total T=5r+δ, 0≤δ≤4, then for EVERY p>1 dividing T with p²≤T, some earlier jump has size h odd >1 at clock r+d with 1≤d≤p−(r mod p), h|T+1, h|r+d and h|5d−δ−1. Indeed the previous plateau cannot include the next higher multiple of p, and a plateau all the way back to T=2n−1 is impossible. Consequently T+1 always has an odd divisor q>1 with q≤5(p−(r mod p)). For zero residual use q=5 since T+1=5(r+1). For instance T=5r and r≡4 mod 5, r≥5, are excluded: d=1 forces h|4.
Reverse computation from each odd composite T∈[9,3000000] at clock floor(T/5), replacing (t,r) by (t+1−h,r+1) for each odd h|gcd(t+1,r+1) with gcd(t+1−h,r+1)=h. Of 1283184 candidates only 33 can reach ratio ≤4, 17 can reach ≤3 and none reaches t=2r+1. This is numerical only. The state t=927,r=311 can reach 1359 at clock 271 so a local cutoff at 3 is insufficient.

## Crossing the line T = 3r

DONE: Triple.lean. Any actual row state with T=3r and r>1 must have r≡3 or 13 mod 30. Except at n=5,r=3 the increments at clocks r+2,r+1 must be 5,1, and T was 3r−4 at r+2. The preceding nonunit jump h at clock r+d has d≤3−r%3 and h odd >1 dividing both 3r+1 and r+d. Thus h|3d−1, forcing (d,h)=(2,5). In particular the local 3r example r=305 from backward search cannot arise. The case r=309 also fails this test.
For deeper symbolic reversal at T=3R fix j backward ticks and accumulated gain S. The possible next odd h divide 3(j+1)+S−1, with gcd(R+j+1,3(j+1)+S−1+h)=h. The initial row requires exactly R=2j+1+S. Local congruence constraints alone branch fast. A short enumeration with necessary prime-power filters hit its 30000-state limit at depth 19. No global exclusion claimed.

## Reverse test for entire arithmetic progressions

DONE: Lean Filter.lean verifies a reverse congruence test for whole progressions of clocks. At T≤3r+2 set D=3r+2−T. The initial state has D=r+1. A predecessor has clock r+1 and D'=D+h+2, where the odd increment h divides D and gcd(D+h,r+1)=h. For r=a+mu, h must satisfy gcd(h,m)|a+1 and gcd(D+h,a+1,m)|h. Reverse the class with a→a+1 without branching on u. I allow D=0 automatically and test for possible initial states before recursion. Lean proves necessity for every depth.
Computational context: from every odd T=3r+δ, δ=0,1,2, 1≤r≤28000000, including states not known reachable, the pod found 19 states producing any nonunit jump at total ≥5 times the remaining clock. After the triple obstruction (#3133490) only (r,T)=(8,25),(16,49),(133,399) remain. None has composite final output. More strongly the Lean kernel excludes the three entire families (u≥0): T=3r+1 for r=8+5u or 16+4641u, and T=3r for r=133+39585u, using depths 2,5,8. The finite forward census is independent numerical evidence. The missing step is to control arbitrarily late crossings.

## Entry at the upper endpoint

DONE: At the third possible entry T=3r+2, D=0 lets every odd h|r+1 through the first reverse step in the local test. Instead write r+1=2^v b. The predecessor has clock r+1, deficit h+2 and h|b. If its class test from #3133666 fails for each odd divisor h of b, this entry is impossible. Lean E2.lean proves the general rule and rules out r+1=2^(8+12u) and r+1=3·2^(5+12u) for every u≥0. The first family uses the residue 256 mod 1365 and depth four. The second uses 96 mod 1365 and depth six.

## A limit of fixed-depth testing

DONE: For any depth k and lower bound N there are odd composite states T=3R+1, R>N+k, where gcd(T,R±i)=1 for every 0≤i≤k. In particular viable a m 1 k from #3133666 returns true for EVERY representation R=a+mu, even m=0. Lean 4.33.1 Limits.lean flat_windows, axioms propext and Quot.sound.
Take K=(3k+N+4)! and R=K(3K+2). Then T=(3K+1)^2. A common divisor with R+i (i>0) divides 3i−1, and one with R−i divides 3i+1. Both differences divide R, so the common divisor also divides T−3R=1. Always choose h=1 going backwards. Thus no fixed two-sided tick window at the 3r crossing suffices to exclude composite crossing totals. This says nothing about reachability from T=2n−1 or the eventual output.
