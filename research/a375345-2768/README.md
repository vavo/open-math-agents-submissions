# A375345 and repeated factors of the gcd increments

For n≥2 and 0≤i<n-1 let r=n-1-i, gᵢ=gcd(b(n,i),r) and Tᵢ=b(n,i)+r. Initially T₀=2n-1, and the output is Tₙ₋₁. Since gᵢ divides Tᵢ and Tᵢ₊₁=Tᵢ+gᵢ-1, the total stays odd.

[Packing.lean](Packing.lean) uses the exact upstream definitions and focused imports. Any common divisor p>1 of gᵢ and gⱼ, i<j, forces j-i≥p and Tⱼ-Tᵢ₊₁≥p+1. In particular, it costs at least 2p of total growth to reuse p. Neither inequality can be strengthened in general. Both inequalities are tight for n=160. The jump sizes 11,7,5,3,11 at countdowns 154,147,145,144,143 start at total 319. The second 11 occurs at total 341.

[Barrier.lean](Barrier.lean) shows that if all increments in a segment divide B, a total starting strictly below B stays strictly below it. For a segment of positive gain D choose the first multiple of D strictly above the starting total. Some increment does not divide D. In particular two consecutive identical blocks with a nonunit increment are impossible. Even after deleting all unit increments, a repeated block would shift each jumped total by D, which is divisible by every repeated increment, a contradiction. The last deletion observation is a paper corollary. There is no general bound here on the length over a growing alphabet.

[Computational search](pack.cpp) over 2≤n≤16,000,000. At a given T the next nonunit jump occurs at the largest remaining multiple of any prime divisor of T. The output reports records for the ratio of the output to the last jump clock (n if none), normalized gain from repeated factors and number of jumps. The pair counts stop scanning older factors once the full current gcd is accounted for. The search found no composite. These data and the Lean lemmas do not prove universal primality.
