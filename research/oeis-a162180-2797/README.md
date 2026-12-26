# A162180, local constraints and long excursions

Partial research only. The registered question starts at (1,1). See [scope](scope.md) and [OEIS](https://oeis.org/A162180). These results do not establish infinitely many visits to 1.

* Rebound.lean copies AdjacentDivisors from upstream main fe91a1f002db735bb6ab05cc35776ca4c349189a. At high h and modulus m=s h, adjacent complementary divisors s<q with q>max(s²,s+1) force adjacent s+1,q at m+h.
* Floor.lean defines Cross as the up and down moves of the normalized recurrence. Any seven consecutive low values contain 1 or a value ≥4. See the two local axiom reports. In the Mathlib environment for Lean 4.33.1, build Rebound.lean to Rebound.olean, then check Floor.lean with the current directory on LEAN_PATH.
* construction.note gives a written CRT argument for arbitrarily long excursions confined to low values 2 through 4 after an initial 1. The starting moduli vary. The statement about seven values thus cannot extend to any finite window with threshold 5 for arbitrary starts.
* runs.py checks examples with direct divisor iteration using orbit.py. The latter also checks the prefix against the OEIS b-file when run as a script with an iteration count ≥43 and bfile available. ports.py enumerates short segments under cutoff 12 as a discovery aid only.
