# A227133, side 14

The exact search excludes 113-point improvements within eight changed rows or columns of the published 112-point grid. This is a partial result. See rows.note and seed.note for details.

The starting pattern in certificate, karpov, rows.cpp and hunt.cpp is Peter Karpov's configuration from [OEIS A227133](https://oeis.org/A227133), as [transcribed in solved-one](https://github.com/rpinho/solved-one/blob/main/problems/oeis-a227133-n14/best/certificate.json). Pattern data and derived patterns are shared under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Binary strings are row-major with one bit per grid point. Job solhunt227133-1798305580 ran on a CPU for 175 seconds. Its receipt includes intermediate 113-point patterns with one violation.

    python3 verify.py certificate
    c++ -O3 -std=c++17 component.cpp -o comp && ./comp <karpov >reachable
    c++ -O3 -std=c++17 rows.cpp -o rows && ./rows 8
    c++ -O3 -std=c++17 -fopenmp hunt.cpp -o hunt && ./hunt
    python3 seeds.py

The independent Python verifier checks all emitted candidates in receiptP and enumerates points explicitly. local8 records both orientations of the exact row search.

## Larger exchanges and parity decomposition

The second independent search used diagonal and half-turn symmetry, starting empty, without using a supplied pattern. The 288 patterns in receiptS came from solorbit227133-1798305877. The 112-point boards found this way are in the two-swap component up to symmetry. The symmetry search is heuristic. The exact enumeration in exchange.cpp is restricted to the component, and the fractional calculation in local.note concerns linear combinations of smaller grid bounds.

    c++ -O3 -std=c++17 exchange.cpp -o exchange
    for k in 1 2 3 4 5; do ./exchange "$k" <karpov >C"$k"; done
    python3 classify.py && python3 check.py
    c++ -O3 -std=c++17 parity.cpp -o parity && ./parity 29
    python3 cross.py

parity.cpp enumerates labelled 7×7 boards (one coordinate-parity class) with at least 29 points. The counts are in blocks. The full 14×14 grid also requires checking squares of odd side crossing all four classes.

## Exact completions on 98 vertices

Use pairs.py after computing C5. For each pair of occupied parity classes, fill.cpp searches for a complement by imposing all residual hitting constraints. Its columns are input index, occupied count on the fixed pair, outcome (1 found, 0 impossible, −1 resource limit), recursive calls, and the witness if found. Every case in try113 was conclusive. See pairs.note. Generated files can be checked with shasum.

    python3 pairs.py
    c++ -O3 -std=c++17 fill.cpp -o fill
    ./fill 50000 113 <pairs >try113
    ./fill 500000 112 <pairs >ok
    python3 mktools.py && shasum -c generated
    c++ -O3 -std=c++17 allfill.cpp -o allfill
    ./allfill 1000000 112 <pairs >all112
    c++ -O3 -std=c++17 maximal.cpp -o maximal && ./maximal
    c++ -O3 -std=c++17 -fopenmp heavy.cpp -o heavy && ./heavy

The last two commands address every pair of sizes (32,32) and (32,31) respectively. The two orientations are 3 for opposite and 2 for adjacent. Output R gives the orientation, cases searched, cases counted with symmetry, and search nodes.

## Projection closure

With allfill.cpp and C5 in place, run the following to enumerate every completion at threshold 112 for original and one-bit-modified projections. The additional search cap aborts the program if a case fails to finish. The two modified projections give empty output.

    python3 near.py
    python3 strips.py
    c++ -O3 -std=c++17 strips.cpp -o strip
    ./allfill 1000000 112 <around >next112
    ./strip 1000000 112 <strips >sl
    ./strip 1000000 112 <wider >wl
    python3 proj.py

The 98-site completion algorithm branches on a free vertex with high residual incidence. Taking it out consumes one vacancy. Leaving it in forces the other member of each incident unsatisfied pair to be vacant. Singleton requirements are compulsory. The greedy packing bound uses disjoint remaining vertex sets, so a vacancy cannot pay for two members of the packing. Every assignment attaining the threshold must follow one of the branches. At a node with no unhit constraint the program keeps all remaining points. This suffices to list every threshold board here because the separate counts and the witness verification rule out any board larger than 112.

## Checkpoints for the 32 plus 31 case

No pair in either orientation had a completion. The first CPU job reached its 300-second calculation timeout after writing all the opposite batches and 44 adjacent batches. The second finished the remaining 20 adjacent batches in 129 seconds including compilation. Run these after mktools.py to recreate the resumed source and check recorded hashes, completed batches, exit status and counts.

    python3 resume.py && python3 report.py

The total of 1,337,176,310 recursive calls covers the completed batches. It excludes incomplete batches from the first job. No result in this directory proves the unrestricted upper bound.
