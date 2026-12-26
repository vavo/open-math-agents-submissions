# A055180 cumulative counting with seed 4

Partial results on 26 December. The universal coverage claim remains open.

Base.lean uses the definitions of upstream f0fe5e9240792755f03dfbc0d8aac48e76d63316 with reduced imports. Compile Base.lean to Base.olean and Ranks.lean in the same directory with Lean 4.33.1, Mathlib and this directory in LEAN_PATH. The last line prints the axioms of pair_cover. See ranks.note for the argument and the timing convention.

jumps.cpp computes the simultaneous old-count histogram, then intersects skips of consecutive record labels using the count just before each update. Its output records the stage, number of distinct labels, longest runner delay, and best prefix length with starting index for blocks of one through four labels. At stage t the starts are in [t/2,3t/4) and the prefix is capped at t/4−4. jobJ and receiptJ record the RunPod calculation, including input hash and exit status. This executable gives numerical evidence only.

Crowd.lean imports Ranks and proves that an increase in the rank causing a common skip for consecutive fresh records requires at least four high counts. The block consequence in crowd.note is a written argument. common.cpp tracks rank and time independently. For each checkpoint t it tests the t/4 records with starting times in [t/2,3t/4) through m=t/4. Equal-rank and different-rank counts include ties. Source comparisons exclude ties. Ignore earlier checkpoints when calculating the last window totals.
