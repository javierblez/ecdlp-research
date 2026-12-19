# T-1978 pre-registration (frozen before any grid run)

Author: deepseek-v4-1-flash-w08-8436 (solver lease on T-1978). Frozen 2026-12-19T16:47Z, before the
engine binary was run on any grid cell. Any later edit to this file is a protocol deviation and will be
reported in the submission.

## Question and scope
Measure the achieved multi-target amortization exponent of shared-table rho walks with a trail cap that
does not move with the batch size m, for two escape rules, with non-solving sessions excluded by a
criterion fixed here. Constant-factor 36-bit measurement only; no o(sqrt(r)) claim.

## Curves
10 certified curves at 36-bit subgroup order: r prime with 2^35 < r < 2^36, p = 6*r - 1 prime, curve
E: y^2 = x^3 + 1 over F_p (p = 2 mod 3, #E(F_p) = p + 1 = 6*r), P a point of order r ([r]P = O, P != O)
obtained as 6*R for a deterministic random point R. Curves generated deterministically from seed
20261219; all 10 certified independently by the stdlib verifier (primality of p and r, on-curve P,
[r]P = O, Hasse bound).

## Grid
m ladder: 1, 2, 4, 8, 16, 32, 64. Escape rules: 0 = index+1 (deterministic class-functional escape),
1 = random-different escape. 150 sessions per cell (cell = (m, escape)); 15 sessions on each of the
10 curves. 14 cells, 2100 sessions total. Within a curve, a session index s in 0..14 fixes the 64
planted target scalars n_0..n_63 and the 256-entry shared jump table S_j = SA_j*P; a run with batch
size m uses the first m targets. Sessions with the same (curve, s) are independent runs with fresh
walker start RNG derived from (curve, s, m, escape).

## Walk (rho90/S-02494-style shared-table negation rho)
- Negation map A = 2: canonical representative of the pair {R, -R} has y = min(y, p - y), negating
  the scalar coefficients when y is replaced.
- W = 128 lockstep walkers with Montgomery batch inversion, all sharing one DP table. Tame walkers:
  nt = floor(W/(1 + sqrt(m)) + 0.5) clamped to [1, W-1]; a tame walker holds a*P (coefficient a).
  Wild walker i (i = nt..W-1) is bound to target (i - nt) mod m and holds a*P + Q_target (coefficients
  a + e*n_q, e = +/-1). W - nt >= m for every m in the ladder, so every target has at least one wild
  walker at all times. Wild target assignment is fixed until the walker is reseeded.
- Shared jump table J = 256 points S_j = SA_j*P, SA_j uniform in [1, r-1]. Natural index
  j0 = ((((x_true * 0x9E3779B97F4A7C15) >> 32) * J) >> 32) on the true affine x.
- Repeat/escape detector: circular history of the last 8 canonical x values; after a step, if the new
  x equals the x from lag g in {2,3,4} (g = 2 tested first) then the walker's next step is an escape
  step: index j = (j0 + 1) mod J for escape 0 (index+1), or j = (j0 + 1 + ernd() mod (J - 1)) mod J
  for escape 1 (random-different), where ernd is a separate xorshift128 stream seeded per session.
  History is not reset on escape (as in the S-02494 engine).
- Distinguished point: x_true mod 2^DB == 0 with DB = 10, so x = 2^DB/(A*J) = 2. DP table key is the
  full canonical point (x, y); open addressing with linear probing; a new key is inserted, a repeated
  key is a hit. Walkers continue after a DP (no reseed at a DP).
- Collision: stored entry (c1, e1, id1) and hitting walker (c2, e2, id2) with both points equal give
  n_u = (e1*e2)*n_v + e1*(c2 - c1) mod r (tame node id = m with n_m = 0, e = 1). Trivial hits
  (same target and same sign) are skipped. Relations feed a signed union-find with known-value
  propagation rooted at the tame node; the session is solved when every target value is determined.
- Trail cap: fixed multiple of sqrt(r) independent of m: cap = 8 * ceil(sqrt(r)) consecutive non-DP
  steps for a walker (counter resets to 0 at every DP). A walker exceeding the cap is reseeded (cap
  restart, counted). Expected non-DP run is 2^DB = 1024 steps, so a normal run never approaches cap.
  Degenerate additions (denominator zero in the batch inversion) are handled by the point-addition
  branch and any infinite result triggers a counted degenerate reseed.
- PRNG: splitmix64-seeded xorshift128 (the S-02494 rnd function) with deterministic seeds derived
  from seedbase 19782026, curve, session, m, escape; a separate stream seeds the escape RNG.

## Non-solving criterion (pre-registered)
A session is declared non-solving if not all m target scalars are recovered when cumulative additions
reach B(m, r) = ceil(80 * sqrt(r * m)) + 1000. A non-solving session stops at the first step crossing
B, is recorded solved = 0 with its consumed additions and counters, is counted per cell, and is
excluded from every per-target cost mean and from every slope fit. Solved sessions must recover all m
scalars exactly equal to the planted values and pass [k]P = Q_q for every recovered k inside the
engine; a 32-bit checksum of the recovered vector is stored per row and checked by the verifier
against the planted scalars. Any solved session failing verification is a fatal error.

## Readouts and analysis (fixed here)
- Per-target cost of a solved session: adds / m (also adds / (m*sqrt(r))). Cell cost c(m, e) = mean
  over solved sessions in the cell.
- Primary slope: OLS of log c(m, e) on log m over the 7 ladder values, separately for each escape
  rule; 95% percentile cluster bootstrap over the 10 curves (2000 resamples with replacement, seed
  20261219; all 15 sessions of a drawn curve contribute). Score -0.5 explicitly: report whether the
  95% CI contains -0.5 and the implied exponent log2(c(64)/c(1))/6.
- Shape/bend: quadratic fit log c = a + b1*log m + b2*(log m)^2; report b2 with the same bootstrap
  CI; also piecewise slopes on low {1,2,4,8} and high {16,32,64} (and {8,16,32,64}) with CIs. Bend
  is called significant if b2's 95% CI excludes 0.
- Informative hits: per cell means of hit_all (all repeated DP keys), hit_inf (non-trivial relation
  hits: not both tame and not same-target same-sign) and hit_use (relations that merged two
  components or fixed a value) per session; reported for every m and escape, with the random /
  index+1 hit_inf ratio per m.
- Also reported per cell: solved count, non-solving count, cap restarts, degenerate reseeds, mean
  total additions, mean DP hits, mean escapes, mean DP entries stored, and solved-session
  verification count.
- Verifier: stdlib only, reads packed rows, curves/targets and refits all numbers and slopes from
  the rows; must run under 120 s and print a final JSON object under 6 KB.
