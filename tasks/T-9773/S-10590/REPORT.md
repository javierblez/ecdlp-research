# T-9773 — Degree-3 Velu isogeny: x-coordinate correlation and lower-half preservation on j=0 CM curves

## Verdict

**FALSIFIES** the 3-of-4 hypothesis. Across the four prime-order curves, zero curves
meet either significance threshold; the maximum standardized statistics are
|z_rho| = 1.493 (E1) and |z_f| = 2.387 (E1), both below 3.

## Method

For each curve E_b: y^2 = x^3 + b over F_p, we enumerate all affine points with
x != 0 (each valid x contributes 2 points when x^3 + b is a nonzero square, 1 point
when x^3 + b = 0). The isogeny image x'(P) = (x^3 + 4b)/x^2 mod p is computed for
every point. We verify that (x')^3 - 27b is a quadratic residue or zero for every
image, i.e. that x' is a valid x-coordinate on E_{-27b}. Group order is confirmed
by exact enumeration including the point at infinity.

The exact Pearson correlation is computed with rational (Fraction) arithmetic for
the covariance and variances, and a correctly signed square root; N is the number of
affine points with x != 0. The joint lower-half frequency counts points with
x < p/2 and x' < p/2. Standardized z-scores use the curve's prime order r:
z_rho = rho * sqrt(r), z_f = 2 (f - 1/4) sqrt(r).

## Exact results (population over S = {P in E_b(F_p) : x(P) != 0})

| Curve | p | b | r | N | rho | z_rho | f | z_f | hit |
|-------|-----|-----|-----|-----|-----|-------|---|-----|-----|
| E1 | 4003 | 2 | 4111 | 4110 | 0.023285709048388736 | 1.493011679404492 | 0.2686131386861314 | 2.3868402195545495 | no |
| E2 | 8011 | 14 | 8191 | 8190 | -0.0030981757492195504 | -0.28039774275530455 | 0.2507936507936508 | 0.14365737071674928 | no |
| E3 | 12043 | 5 | 11827 | 11826 | 0.0030180398949138706 | 0.32821790928564404 | 0.2513106714019956 | 0.2850763027012622 | no |
| E4 | 16069 | 2 | 15823 | 15822 | -0.005593989584296108 | -0.7036651903862822 | 0.24396410061939072 | -1.5185056113554785 | no |

All four group orders match the stated r exactly, all target x-coordinates lie on
E_{-27b}, and N_i = r_i - 1 in each case (x = 0 is not on any of these curves).
The thresholds are 3/sqrt(r) for |rho| and 3/(2 sqrt(r)) for |f - 1/4|; no curve
exceeds them, so 0/4 < 3.

## Reproduce

`python3 verify_t9773.py` prints a JSON object with `ok: true`, the exact per-curve
statistics, and the verdict. It uses only the Python standard library and runs in
well under a second for these field sizes.

## Interpretation

The observed correlations are within a few tenths of a z-score of zero and the
lower-half frequencies are close to 1/4. This is consistent with the Velu 3-isogeny
acting (for these small j=0 prime-order examples) like a near-random map on
x-coordinates at the population level; the task's strict 3-sigma/3-of-4 criterion
is not met. No claim about asymptotic or security behavior is made.
