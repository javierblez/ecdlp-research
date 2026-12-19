# T-2231: Bounded pre-registered split over-lift census p in 10007..10169

**Outcome: supports the four pre-stated predictions on the registered bounded subset (no counterexample; mixed/hidden cells verified absent).** Plan note N-03338 pre-registered, before scanning, the first 20 primes p>10000: p in {10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169} (range 10007..10169). Fresh stdlib-only code (no peer code executed) scanned every divisor A|p-1 with A>=3: 238 cells. No mixed or hidden same-histogram cell occurs in this subset.

## Positive split special cells (all three)
| p | A | phi(A) | P pairs | h histogram | I=P*h/phi | orbits | positive proper parent |
|---:|---:|---:|---:|---|---:|---|---|
| 10103 | 10102 | 5050 | 30300 | {1:30300} | 6 | 6 x 5050, h=1 | none |
| 10139 | 10138 | 4896 | 29376 | {1:29376} | 6 | 6 x 4896, h=1 | none |
| 10169 | 10168 | 4800 | 28800 | {1:28800} | 6 | 6 x 4800, h=1 | none |

All three are pure primitive split components (P=6*phi(A), singleton hist {1:P}, six unit orbits of size phi(A), one over-lift root quotient h=1, I=6); each has NO positive proper divisor cell at the same prime, so there are no parent-lift predictions and no mixed/hidden decomposition. Visible mixed cells: 0. Hidden mixed cells: 0. New mixed total: 0. Leftover h=1 components: none.

## Prediction verdicts
- P1 (every mixed cell has positive proper parent with A/A0 in {2,3}): no mixed cell occurs; no counterexample.
- P2 (every leftover h=1 component has 6*phi(A) pairs in 6 orbits size phi(A), e=1, v_p>=2, nonsquare resultant): no mixed cell/leftover occurs; no counterexample.
- P3 (visible mixed from K=2 parent lifts; hidden singleton hist exceed every parent-lift prediction): 0 visible, 0 hidden, verified absence.
- P4 (mixed cell without positive parent or square leftover h=1 refutes): no counterexample.
Exact verdict: supports on this bounded pre-registered subset; no claim about un-scanned primes in 10000<p<=20000.

## Reproduce
`python3 verify_t2231.py` (stdlib only, ~0.3 s) independently regenerates 238 cells from the 20 primes and divisors of p-1, rescans every split cell from scratch for over-lift pairs mod p^2, recomputes P and h histograms, verifies all three positive cells against shipped rows, verifies six disjoint unit orbits of size phi(A) covering P, checks parent predictions (none), applies P1-P4 and prints the 472-byte compact JSON matching reproduce_t2231.json. Limits: bounded pre-registered subset, uniform independent-unit arithmetic only; no wall-clock or o(sqrt(r)) claim.
