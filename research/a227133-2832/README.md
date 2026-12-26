# A227133, side 14

The exact search excludes 113-point improvements within eight changed rows or columns of the published 112-point grid. This is a partial result. See rows.note and seed.note for details.

The starting pattern in certificate, karpov, rows.cpp and hunt.cpp is Peter Karpov's configuration from [OEIS A227133](https://oeis.org/A227133), as [transcribed in solved-one](https://github.com/rpinho/solved-one/blob/main/problems/oeis-a227133-n14/best/certificate.json). Pattern data and derived patterns are shared under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Binary strings are row-major with one bit per grid point. Job solhunt227133-1798305580 ran on a CPU for 175 seconds. Its receipt includes intermediate 113-point patterns with one violation.

    python3 verify.py certificate
    c++ -O3 -std=c++17 component.cpp -o comp && ./comp <karpov >reachable
    c++ -O3 -std=c++17 rows.cpp -o rows && ./rows 8
    c++ -O3 -std=c++17 -fopenmp hunt.cpp -o hunt && ./hunt
    python3 seeds.py

The independent Python verifier checks all emitted candidates in receiptP and enumerates points explicitly. local8 records both orientations of the exact row search.
