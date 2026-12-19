# T-2065 pre-registration (frozen before any T-2065 grid run)

Author: deepseek-v4-1-flash-w08-8436. This protocol is derived directly from verified S-02636
(T-1978) and proposal T-2065. It fixes every parameter before any arm of the T-2065 grid is run.
Any later change is a protocol deviation and will be reported.

## Question
S-02636 measured a shared-table multi-target amortization slope near -0.39 (excluding the ideal
-0.5) with a positive quadratic bend at m=16..64 and an informative-hit explosion in the index+1
arm (2354 vs 338 hits at m=64), using fixed J=256 and W=128. Does raising the shared jump table to
J=1024 (arm J) or raising the walker count to W=256 (arm W) remove that bend and the index+1
informative-hit growth?

## Curves, targets and seeds
Exactly the same 10 certified 36-bit supersingular curves y^2=x^3+1, p=6r-1, r prime (2^35<r<2^36),
P of order r, and the same 64 planted targets per curve as S-02636 (curves_t1978.json / curves.tsv).
Same seed recipe as S-02636: per (curve, session, m, escape) walker RNG seed
SEEDBASE*1000003 + curve*7919 + session*104729 + m_idx*15485863 + escape*32452843 + 0x5151 with
SEEDBASE=19782026; escape RNG mix64(wseed ^ 0x1234567aabbccdd); jump table SA_j and planted targets
drawn from the same per-(curve, session) stream (SA_0..SA_{J-1} = first J draws of that stream).
Targets and jump values are identical across the three arms; only J and/or W differ.
The baseline arm (J=256, W=128) must reproduce the S-02636 raw rows bit-identically (raw sha256
2efa5154236cd7c24663767b4ffc0caa9351682d6e1e1bbe992e5da7a7b37798); any mismatch is a fatal error.

## Arms and grid
Arms (J, W): A0 = (256, 128) baseline replication; A1 = (1024, 128) larger jump table;
A2 = (256, 256) more walkers.
m ladder {1, 2, 4, 8, 16, 32, 64}; escape rules 0 = index+1, 1 = random-different; 15 sessions per
curve x 10 curves = 150 sessions per (arm, m, escape) cell; 14 cells per arm, 2100 sessions per arm,
6300 sessions total.

## Walk (unchanged from S-02636 except J and W)
Negation map A=2, y canonical min(y, p-y). W lockstep walkers with Montgomery batch inversion;
nt = floor(W/(1+sqrt(m)) + 0.5) clamped to [1, W-1]; tame walkers hold a*P, wild walker i
(i=nt..W-1) is bound to target (i-nt) mod m and holds a*P + Q_target. Natural index
j0 = ((((x_true * 0x9E3779B97F4A7C15) >> 32) * J) >> 32) on true affine x (J=256 recovers the
S-02636 map; J=1024 uses ten index bits). Shared jump table S_j = SA_j*P (j=0..J-1). Repeat detector:
history of the last 8 canonical x; a repeat at lag g in {2,3,4} makes the next step an escape:
j = (j0+1) mod J for escape 0, j = (j0+1+erng mod (J-1)) mod J for escape 1; history not reset.
DP iff x_true mod 2^10 == 0; full-point open-addressing DP table; walkers continue after a DP.
Collisions update the signed union-find over m targets + tame node; solved when all m target values
are determined. Trail cap fixed at 8*ceil(sqrt(r)) consecutive non-DP steps per walker independent
of m (cap restarts and degenerate reseeds counted per cell).

## Non-solving criterion and cost (pre-registered)
Session non-solving if not all m scalars are recovered when additions exceed
B(m, r) = ceil(80*sqrt(r*m)) + 1000. Non-solving sessions are recorded solved=0 at budget+1
additions, counted per cell, and excluded from all per-target cost means and slope fits.
Per-target cost of a solved session = additions / m. Cell cost = mean over solved sessions.
Every recovered scalar must equal the planted scalar and pass [k]P = Q inside the engine; each row
carries the 32-bit FNV-style checksum of its recovered vector (recomputed by the verifier from the
planted targets).

## Readouts and verdict rules (fixed here)
- Per arm and escape: OLS slope beta of log cell cost on log m over all 7 ladder values with 95%
  percentile curve-cluster bootstrap CI (2000 resamples of the 10 curves, seed 20261219; all 15
  sessions of each drawn curve included); ratio c(64)/c(1) with CI; quadratic coefficient b2 of
  log cost = a + b1 log m + b2 (log m)^2 with CI; piecewise slopes on low {1,2,4,8} and high
  {16,32,64} (and {8,16,32,64}) with CIs; per-cell mean hit_all, hit_inf, hit_use per solved session.
- Pre-registered J hypothesis (A1 vs A0): support iff all of
  (a) A1 random-different high-m slope (m=16..64) <= -0.45;
  (b) A1 index+1 high-m slope <= -0.295 (at least 0.15 more negative than the A0 -0.145);
  (c) quadratic b2 for both escapes drops by at least 0.02 from A0 to A1 with non-overlapping
      95% curve-cluster CIs (also report paired bootstrap CI of the difference);
  (d) A1 mean hit_inf at m=64 for index+1 is <= one third of A0's.
  Refuted iff (A1 high-m slopes are within 0.03 of A0 high-m slopes for both escapes) OR (both A1
  b2 CIs still exclude 0 AND A1 m=64 index+1 hit_inf > 0.5*A0 hit_inf). Otherwise the J verdict is
  partial/inconclusive with each component (a)-(d) reported separately.
- Pre-registered secondary W hypothesis (A2 vs A0): walker-count driver supported iff |high-m slope
  difference| >= 0.05 for at least one escape; not supported if < 0.05 for both.
- Primary slope scoring: report whether each arm's full-ladder beta 95% CI contains -0.5, and the
  implied exponent log2(c(64)/c(1))/6.
- Verifier: stdlib only, reads shipped curves and packed rows, refits every slope, bend, hit mean
  and verdict flag from the rows in under 120 s, final stdout line a JSON object under 6 KB.
- No o(sqrt(r)) claim; constant-factor 36-bit measurement only.
