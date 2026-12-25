# MO 404618 · local exchange certificates

Partial research for the unequal-height case. No upstream solution is claimed.

* Core.lean uses the exact definitions from mo-404618.lean. The time reversal and simulator are adapted from @mjkang-estrella’s proof of mo-404618.R1.H2.R1.H1. Rep records only rows 1 through 42 of a 64-wide board. The guarded run checks both reads at every step. Colors elsewhere are arbitrary.
* Phases.lean proves OMA.Chase.finish. Under the problem’s parity hypotheses, reaching any one of 20 translated local windows implies the half-turn witness of mo-404618.R1.H2.R1. It does not establish entry. Compile Core and then Phases with Lean 4.33.1 and project Mathlib. Phases.py reproduces the inputs from receipt3. No computation external to Lean is trusted by the proof.
* meet.cpp compares the two-ant trajectories to the solo word. front.cpp probes the response on a static solo trail. scatter.cpp records the two-ant encounter at d=-15 for 23 consecutive odd gaps. Each receipt includes the source hash, timestamps, output and exit status.

For starts (0,0), (x,x-d), the experiment suggests that 41 of the 46 odd d from -15 through 75 lead to 12-tick motion by (-2,-2) at time q = 52x+k(d), versus 104 ticks per such move for the leader. Set z = floor((q-11000)/92). The predicted exchange window at q+12z is anchored at (-65,-33)-(2z,2z). The phase q mod 92 can take 23 values. Phases 6, 38, 54 have long return excursions. Five d exhibit 104-tick motion instead. The general classification and smaller offsets still need proof.

Pursuit.lean checks the 12-step block for arbitrary repetition count. While the leader is below the two rows being crossed, six prescribed colors suffice for the follower to descend two rows without changing the board farther south. The theorem from_solo transfers a local exchange certificate from the leader's solo board to the actual two-ant orbit under these hypotheses. Core and Phases now use only rows 1–42. Row 43 can differ from the solo board. entry.cpp and receipt4 record simultaneous numerical runs, including repeated controls, with 6,762 window checks and zero discrepancies.

Highway.lean and Terminal.lean remove all per-block assumptions. For a leader on the computed 104-tick highway, long_chase only needs a single entry condition. Use the phase coordinate r = (q - 11000) mod 92 here. Its three exclusions 2, 46, 78 correspond to q mod 92 equal to 54, 6, 38. Base describes the leader and relevant board at the translated reference time. Shadow requires the follower at p facing south, with the same leader state and same board at or below p as the 92n+r tick continuation of Base. The conclusion is the exact half-turn witness, for arbitrary n. Proving initial entry remains separate.

Big.lean, Start.lean and Opening.lean check the blank-board opening for separations (111+2n,126+2n). Through time 14120+104n the ants stay on opposite sides of the cut at y=22. The follower has a uniform Base chart anchored at (39,75). The remaining middle segment to the south-facing start of the pursuit has length 2190 ticks (the travel terms in n cancel).

**Blank-board theorem.** Period.lean proves family_period for starts (0,0), (111+2n,126+2n) for every natural n outside the residue classes 8,13,17 modulo 23. It gives the exact requested formula T=4(2k+1) for the least positive return up to interchange. The proof uses the reduction of @heitorefernandes. Family.lean proves the half-turn even without assuming return. Rows.lean and Connect.lean certify the 2190-tick transfer on a local rectangle. At time 14120+104n, the upper part comes from the follower's translated chart and the lower part is the untouched portion of the leader's original trail. After the transfer the follower is at (-72,-51), facing south. The remaining phase is (2190+104n) mod 92.

To replay in order, compile Core, Phases, Pursuit, Highway, Terminal, Big, Start, Opening, Rows, Connect, Family and Period. These are partial results. The other offsets and the three excluded residue classes have no conclusion here.

## Extension to 41 diagonals

Continue the replay with Spread, Align, Wide, All and FortyOne. The last file proves OMA.Chase.Wide.diagonal_period from the blank board for (0,0) and (111+s+2n,126+2n), with s even from 0 through 90 excluding 42,52,54,58,86. The remaining hypothesis is Quick ((latency s + 1 + 104n) mod 92). The latency table and all 41 finite transfers are kernel checked. Because the transfer length is 2 mod 4 and 104 has gcd 4 with 92, this covers 20 of 23 n classes on each of 41 diagonals. No conclusion is drawn about the other three classes.

The numerical excursion.cpp run and receipt5 cover the remaining three classes only for s=0 and only at sampled n. Class 13 mod 23 had 69 exchanges with encounter durations in arithmetic progression. Class 17 had 69 window exits. Class 8 had 49 exchanges and 20 exits. Exiting a finite window does not prove escape.
