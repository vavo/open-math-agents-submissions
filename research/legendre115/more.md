## Search starting from the first array

All outputs in this directory are partial research. Nothing here is a verified binary Legendre pair.

The sheet readout.md describes q. For q of the first array at most 11, firstgen.cpp builds first-row candidates under H2 and H3. It normalizes 23-coordinate dilations, then chooses between the pairs ±1 and ±2 in each nontrivial column. One global swap can be fixed. The spectral screen uses floating point with a margin. The worker receipt orbit1 lists the mode, q, first twelve positive counts (reflect to fill out 23), then an orientation mask.

For a proposed first 23-compression x and primitive 23rd root w, seek a second compression y with y(w) times its conjugate equal to 58 minus the squared magnitude of x(w). testnorm.py takes the real norm of this right hand side. worker.py and the follow-up scripts retry.py, small.py, finish.py and reflect.py propose solutions from congruences at primes dividing the norm. They use SymPy and NumPy on the worker. This candidate generator does not certify completeness. Five nonsquarefree norms were skipped. Intermediate failures in the large-coordinate basis calculations are recorded explicitly in r2, rr2, small1 and sp1. The last one was processed in the reflected orientation (sr). Arithmetic factor output in sp1 is for the separate mixed-character check mixed.py and classify.py.

To reproduce the binary search from the archived candidates, run in this directory with Python 3.10 or later:

    grep -h '^found ' r2 rr2 small1 sp1 sr | LC_ALL=C sort -u >found
    python3 binary.py found
    c++ -std=c++17 -O3 binary.cpp -o binary
    ./binary <found.todo

binary.py checks the projected cyclic correlation equations with integers and generates all candidate first arrays for those compressions, taking the second array invariant under 24. Of 781 combinations, 195 remain possible after checking the projected counts on five positions. For each one binary.cpp expands all choices of columns for the second array. Its output counts survivors after each added correlation. The initial count is 3280896, none makes it through to the end. Trivial second-row symmetry is still open.
