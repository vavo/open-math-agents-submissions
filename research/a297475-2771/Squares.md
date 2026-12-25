# A297475 with 9 ∤ k and 25 ∤ k

**Result.** Suppose k>0, 9 ∤ k, 25 ∤ k. For any nonempty fiber with maximum at most twice its minimum, no solution is divisible by 9 or 25. Lean 4.33.1 checks this part in Local.squares (compile Local then Squares after Peel and Return). In particular the conclusion applies to the original endpoint condition. The following consequences are written arguments.

* Conjecture 2 holds without a size restriction in this family.
* Conjecture 1 holds here if the minimum u has at most 204 distinct prime factors, in particular if v₂(k) ≤ 204. In fact a failure requires at least 205 distinct prime factors of u, 3 ∤ u, 5 ∤ u and u/k ≥ 255/128.
* A nonempty fiber with maximum strictly below twice the minimum has cardinality divisible by four and maximum ≥ 255k/64.

## The obstruction pairs

Suppose x has totient k. Remove powers of two, recording the lost totient as 2^r. If 9 divides x it divides the odd part exactly to exponent two in 3, since a third copy would imply 9|k. Remove a singleton 5, if present, adding 2 to r. The remaining odd part has the form A·s with A=9 or 225, gcd(s,30)=1. Neither 7 nor 13 nor 61 divides s since their predecessors are divisible by 3. If instead 25 divides x after 9 has been ruled out, remove a singleton 3 if present, adding 1 to r. Then A=25 with gcd(s,30)=1, and 11,41 cannot divide s since their predecessors are divisible by 5.

In each row the pair a,b has common totient 2^r φ(A) and b>2a. Beyond the last row for each A, double both entries for each additional unit of r, as both are already even. Each entry is coprime to s. Thus as and bs belong to the original fiber, impossible.

| A | r | a | b |
|---|---|---|---|
|9|0|7|18|
|9|1|13|42|
|9|2|39|90|
|9|3|104|210|
|225|0|175|450|
|225|1|488|1050|
|25|0|25|66|
|25|1|55|150|
|25|2|164|330|

## Counting

Use the core argument of @alchemist2014 with only 3 and 5 stripped. After removing all powers of 2,3,5, group solutions by the remaining t. Write k=2^r φ(t). The four odd parts t,3t,5t,15t have costs 0,1,2,3. Each cost ≤ r contributes exactly one even inverse by multiplying by 2^(r−cost+1), and cost r contributes a further odd inverse. Every odd inverse must be the minimum u, since doubling it gives another inverse and the fiber is narrow.

When there is an odd inverse, its group's r cannot be 2: 5t would be smaller than half the even inverse 12t. For r=0,1,3 the group sizes are respectively 2,3,5. Every other group has r≥4 and size 4. If 5|u then r=3 in its group, proving the second claim of the OEIS entry. Only r=0 with some other group could violate the first. In that case u is coprime to 15.

When there is no odd inverse or the sole odd inverse is coprime to 15, any group with r≥4 forces the maximum to be at least 255k/64. If 17 divides t, use the even inverse with odd part 15t. Otherwise r=4..7 would produce an odd inverse with factor 17 by filling r−4 from the four costs. For r=5,6,7 this would introduce 3 or 5 into the odd inverse, impossible here. For r=4 the odd inverse 17t would be less than half the even inverse 60t. Hence r≥8, and using odd part 255t proves the bound. Therefore any failure requires u/k ≥ 255/128.

Finally each prime p|u costs at least one factor of two in φ(u). At most one p is 1 mod 3 and at most one is 1 mod 5. Bound their factors p/(p−1) by 7/6 and 11/10 respectively. If fewer than two primes are exceptional, use one or both spare bounds for ordinary primes, which are at least 17. For ≤204 primes in total this leaves at most 202 ordinary factors. Their product is bounded by taking the first 202 primes p≥7 with p=2 mod 3 and p≠1 mod 5. The resulting bound is strictly below 255/128 by exact integer comparison in cutoff.py.

The RunPod follow-up solsmallcore-1798201947 tracked occurrence of repeated small primes throughout the odd-part census. No multiple of 9 or 25 occurred in the 597021 primary fibers of size above two or the 33276 secondary fibers, even without the restrictions on k. This last observation is numerical only.
