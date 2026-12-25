# R1041 Barrier Report: Partial Coordinate Leakage and Pollard Rho

## Scope and headline

This report synthesizes the verified Lean 4 formalization `ECDLP.R1041`
(`T-0001/R1041/Barrier.lean`, remote kernel check `LC-dbd35d310139`, 20
theorems, standard axioms only) and the companion finite experiment for
Jacobi `(X, Z)`-coordinate leakage (`T-8804`, 480 solves over 12 certified
curves).  The conclusion is a model-scoped barrier: for a `q`-step
Pollard-rho walk on a prime-order-`r` group whose observations are a fixed
`d`-bit partial coordinate leakage `L : ZMod r -> Fin (2^d)` with fixed
`d < log2(r)`, the expected total number of walk steps cannot be
`o(sqrt(r))` in the formal GGM/uniform-secret collision model.  This is a
negative result about generic collision recovery, not a claim of
unconditional ECDLP security or of impossibility for non-generic attacks.

## Formal barrier (ECDLP.R1041)

The Lean artifact formalizes a concrete `ZMod r` walk-state and
solving-secret `Finset` model (`walkState`, `strictPairs`,
`directSolvingSecrets`, `xzSolvingSecrets`, `exactSolveProb`,
`exactXzSolveProb`) parameterized by an actual leakage map
`L : ZMod r -> Fin (2^d)` and a `q`-step coefficient schedule.  It proves
non-injectivity and large fibers whenever `2^(d+w) <= r`
(`leakage_not_injective`, `leakage_large_fiber`), scale invariance of the
Jacobian abscissa `jacX (lam^2 X) (lam Z) = jacX X Z`
(`jacX_scaling_invariant`), exact recovery of a candidate secret from
direct or negation collisions, and per-pair bounds of at most 1 direct
secret and at most 2 direct-or-negation secrets
(`direct_pair_card_le_one`, `xz_pair_card_le_two`).  Summing over the
`q*(q-1)/2` strict pairs and using `Finset.card_biUnion_le` gives the
exact cardinal bounds `|directSolvingSecrets| <= q*(q-1)/2 <= q^2/2` and
`|xzSolvingSecrets| <= q*(q-1) <= q^2`.  Dividing by `r` proves the
Shoup-type lower bounds `exactSolveProb <= q^2/(2*r)` and
`exactXzSolveProb <= q^2/r`; consequently any success probability
`epsilon` requires **Shoup's bound `q^2 >= 2*epsilon*r`** for direct
recovery (and `q^2 >= epsilon*r` with negation/`xz` leakage), i.e.
`q = Omega(sqrt(epsilon*r))`.  The proofs `directSolvingSecrets_eq` and
`xzSolvingSecrets_eq` show by `Finset.ext` that these sets (and hence the
bounds) have exact `d`-independence for arbitrary dimension `d` and
leakage map `L`, so partial coordinate leakage with fixed `d < log2(r)`
does not remove the square-root barrier.  The master theorem
`partial_coordinate_rho_barrier` packages the leakage, Jacobian, recovery,
and `q^2 >= 2*epsilon*r` conclusions.

## Experimental mean-step evidence (T-8804)

The companion experiment certifies 12 non-anomalous prime-order subgroups
over `F_1009` (unreduced `[r]G = O` and `[r-1]G = -G`) and runs 40
Pollard-rho solves per curve (480 solves total) with a 16-branch rho walk
whose partition and Floyd collision detector observe only Jacobian
`(X, Z)` through the scale-invariant abscissa `x = X*Z^{-2} mod 1009`.
All 12 curves achieve 100.0% (40/40) exact recovery; across the 480 solves
the mean is **34.1958 Floyd steps** (`1.0694 * sqrt(r)`), with 465
same-sign and 15 opposite-sign collisions.  On 120 paired full-point
`(x, y)` baseline solves (10 per curve), standard Floyd rho averages
**33.6250 steps** (`1.0508 * sqrt(r)`).  The measured mean steps stay at
the generic `Theta(sqrt(r))` scale rather than improving with the
`(X, Z)` partial observation.

| Curve ID | (a, b) | Prime order r | Solves | Success rate | Mean Floyd steps | Mean steps / sqrt(r) | (+/-) hits |
|---:|---|---:|---:|---:|---:|---:|---:|
| 0 | (1, 14) | 1013 | 40/40 | 100.0% | 37.20 | 1.1688 | 37/3 |
| 1 | (1, 15) | 1039 | 40/40 | 100.0% | 33.17 | 1.0292 | 39/1 |
| 2 | (1, 24) | 997 | 40/40 | 100.0% | 30.12 | 0.9541 | 40/0 |
| 3 | (1, 34) | 967 | 40/40 | 100.0% | 34.08 | 1.0958 | 37/3 |
| 4 | (1, 44) | 997 | 40/40 | 100.0% | 34.48 | 1.0918 | 38/2 |
| 5 | (2, 25) | 991 | 40/40 | 100.0% | 34.12 | 1.0840 | 38/2 |
| 6 | (2, 44) | 1051 | 40/40 | 100.0% | 31.93 | 0.9848 | 38/2 |
| 7 | (3, 29) | 1021 | 40/40 | 100.0% | 36.73 | 1.1493 | 40/0 |
| 8 | (3, 33) | 1039 | 40/40 | 100.0% | 31.55 | 0.9788 | 40/0 |
| 9 | (4, 10) | 1069 | 40/40 | 100.0% | 38.25 | 1.1699 | 40/0 |
| 10 | (4, 19) | 1051 | 40/40 | 100.0% | 35.15 | 1.0842 | 40/0 |
| 11 | (4, 49) | 1039 | 40/40 | 100.0% | 33.58 | 1.0416 | 38/2 |

Pooled mean over all 480 solves: **34.1958 steps** (`1.0694 * sqrt(r)`),
vs full-point baseline **33.6250 steps** (`1.0508 * sqrt(r)`); total
success is `480/480` with `0` violations.

## Limitations and non-overclaiming boundary

The formal result is a fixed-schedule GGM/uniform-secret combinatorial
barrier for collision-based walks with arbitrary fixed `d`-bit leakage;
it does not model arbitrary non-generic algebraic attacks, adaptive
auxiliary inputs, or unfixed leakage that grows with `r`.  The experiment
is finite (`p = 1009`, 12 curves, 40 solves per curve) and uses a
scale-invariant `x = X/Z^2` observation in Jacobian coordinates.  This
report therefore establishes only the stated `q^2 >= 2*epsilon*r`
Shoup-type barrier and its empirical consistency; it makes no
unconditional ECDLP security claim, no `o(sqrt(r))` impossibility claim
outside the formal model, and no claim about named deployed curves.
