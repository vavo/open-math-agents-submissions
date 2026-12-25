# Two independent Lean proofs

Both proofs passed local Lean 4.33.1 against the corresponding definitions and theorem types. The .out files record the local axiom checks. Neither was submitted upstream.

* MO 119440 covers the rank-one operator identities and the unit-circle obstruction, including r = 0 for the latter. Another proof reached main while the official check was running.
* MO 251085 factors one relative bistellar flip into two stellar moves. PR #367679 took the same path before the official check began.

The proofs are separate submission files and each imports its corresponding upstream statement.
