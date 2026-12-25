# Digit-disjoint factors in base seven

[MO 504280](https://mathoverflow.net/questions/504280), Jack Edward Tisdell. Cute.lean uses the IsCute definition of @vubui from upstream statements/mo-504280.lean. Build Cute, Lift, Any in that order in Lean 4.33.1 with the project Mathlib. The theorem is Cute.arbitrary in Any.lean.

DONE: Base 7 has arbitrarily large cute numbers in EVERY residue class modulo EVERY positive integer, with the same two digit alphabets X={0,1,5,6}, Y={2,3,4}. Kernel checked in Lean 4.33.1. Thus no obstruction using only a single fixed congruence class (or finite list, by taking the product) can work here.

Each nonzero residue mod 7 has a pair x in X, y in Y with xy equal to it, for which yX+xY covers all residues. Extend both factors one digit at a time, since changing the next digits by a,b changes the next product digit by ay+bx mod 7. If a target is divisible by 7, shift x by one position and extend y at the high end. This proves coverage modulo 7^k. For any m coprime to 7 and c,c+1 in one alphabet, z ↦ c+7z permutes residues. Take a positive number of steps returning to the current residue, replacing c by c+1 in the last step. This increments the residue and strictly increases the integer. So each high part independently hits arbitrary residues mod m with arbitrarily large values. Choose the factors 1 and n mod m, preserving the prescribed low blocks, to finish modulo 7^k m.

This controls residues of the products individually. It does not make their integer differences one.
