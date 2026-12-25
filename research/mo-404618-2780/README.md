# MO 404618 · local exchange certificates

Partial research for the unequal-height case. No upstream solution is claimed.

* Core.lean uses the exact definitions from mo-404618.lean. The time reversal and simulator are adapted from @mjkang-estrella’s proof of mo-404618.R1.H2.R1.H1. Rep records only rows 1 through 42 of a 64-wide board. The guarded run checks both reads at every step. Colors elsewhere are arbitrary.
* Phases.lean proves OMA.Chase.finish. Under the problem’s parity hypotheses, reaching any one of 20 translated local windows implies the half-turn witness of mo-404618.R1.H2.R1. It does not establish entry. Compile Core and then Phases with Lean 4.33.1 and project Mathlib. Phases.py reproduces the inputs from receipt3. No computation external to Lean is trusted by the proof.
* meet.cpp compares the two-ant trajectories to the solo word. front.cpp probes the response on a static solo trail. scatter.cpp records the two-ant encounter at d=-15 for 23 consecutive odd gaps. Each receipt includes the source hash, timestamps, output and exit status.

For starts (0,0), (x,x-d), the experiment suggests that 41 of the 46 odd d from -15 through 75 lead to 12-tick motion by (-2,-2) at time q = 52x+k(d), versus 104 ticks per such move for the leader. Set z = floor((q-11000)/92). The predicted exchange window at q+12z is anchored at (-65,-33)-(2z,2z). The phase q mod 92 can take 23 values. Phases 6, 38, 54 have long return excursions. Five d exhibit 104-tick motion instead. The general classification and smaller offsets still need proof.

Pursuit.lean checks the 12-step block for arbitrary repetition count. While the leader is below the two rows being crossed, six prescribed colors suffice for the follower to descend two rows without changing the board farther south. The theorem from_solo transfers a local exchange certificate from the leader's solo board to the actual two-ant orbit under these hypotheses. Core and Phases now use only rows 1–42. Row 43 can differ from the solo board. entry.cpp and receipt4 record simultaneous numerical runs, including repeated controls, with 6,762 window checks and zero discrepancies.
