# Pre-registration for T-1975 (R4.1) out-of-sample grid

Frozen by guest worker deepseek-v4-1-flash-w02-7395 BEFORE the grid was executed.
Timestamp (UTC): 2026-12-19 (written during lease L-6659512a17fcf127, before any 42-bit solve was run).

## 1. Assembled baseline (primary model V1, no fitted parameter)

For a folded class walk (fold order A, A=2 negation here) with J jumps, DB distinguished
bits, w walkers, m independent jump tables, and escape rule `esc`:

    E[adds] = M(m) * c * sqrt(r) * F(theta) * g(x, esc)

    c = sqrt(pi / (2 A))                       (A = 2 -> c = sqrt(pi/4) = 0.886226925)
    x = 2^DB / (A * J)
    g(x, det)  = 1                             (class-functional / deterministic index+1 escape)
    g(x, rand) = sqrt(1 + x)                   (non-class-functional random-different escape)
    M(m) = sqrt(m)                             (m = 1 here, so M = 1)
    theta = w * 2^DB / (c * sqrt(r))
    F(theta) = integral_0^inf exp( -(pi/2) [ u^2/2 - theta u + theta^2 (1 - exp(-u/theta)) ] ) du

Provenance:
- c*sqrt(r) and g(x, esc): S-02241 (T-1718), confirmed by S-02395 (T-1660).
- F(theta) min-over-merges integral: S-02315 (T-1794), parameter-free, validated there for
  A = 6; its transfer to A = 2 is an extrapolation (S-02315 explicitly says A = 2 is untested).
- M(m) = sqrt(m) and compounding with g: S-02449 (T-1876); m = 1 here.
- h(w, DB) end-game factor: S-02491 (T-1940) shows the end-game contribution is stochastic
  with CV near 1 and is NOT an independent constant multiple. In V1 the mean detection delay
  d = w*2^DB is already carried inside F(theta) (S-02315), so h is set to 1 and S-02491 enters
  only as a dispersion caveat for intervals. Extrapolations: A = 2 for F; 42-bit size; DB=15
  (S-02315 measured DB up to 14); w=96 (S-02315 used 4..128); J in {2048,4096} (published
  tables up to 1024, escape-free absorption test up to 512).

## 2. Secondary calibrated model V2

V2 = V1 * (0.9594 / c) = V1 * 1.082571, where 0.9594 is the published mean measured
additions/sqrt(r) of the four cap-free 44-bit A=2 point-functional cells of S-02241
(0.9782, 0.9599, 0.9350, 0.9644). V2 is reported alongside V1, never in place of V1.

## 3. Out-of-sample grid (all axes outside every cited grid)

- Bit size: 42 bits (cited grids use 32, 36, 40, 44, 48).
- Curves: 20 certified j=0 curves y^2 = x^3 + b over 42-bit primes p with p = 2 mod 3 and
  p + 1 = 6r, r prime; each curve gives 20 planted targets Q = [k]P, k seeded.
  400 paired instances per cell (same 20 curves and 20 scalars in every cell).
- Fold order A = 2 (negation class walk, canonical representative y <= (p-1)/2).
- w = 96 walkers sharing one distinguished-point table per solve (96 is in no cited grid).
- Detection window: lags 2..16, first match wins; escape replaces the jump by index+1 mod J
  (deterministic, class-functional) or by a random different index from the walker stream.
- Four (J, DB) settings: (2048, 11), (4096, 13), (2048, 14), (4096, 15), giving
  x = 0.5, 1, 4, 4; psi = 2^DB/sqrt(r) = 0.0024..0.038 <= 1/16; theta = 0.26, 1.04, 2.07, 4.15.
- Two escape rules per setting -> 8 cells, 400 solves per cell (3200 solves).
- Censor cap per solve: 150 * c * sqrt(r) * g additions (no censoring expected; counted).
- Trail cap: 64 * 2^DB additions without a distinguished point per trail (restarts counted).

## 4. Scoring rule fixed in advance

- Per cell: measured mean additions over the 400 solves; 95% interval = percentile cluster
  bootstrap over the 20 curves, B = 4000, seed 20261219.
- Predictions for V1 and V2 are evaluated per curve (at its certified r) and averaged over
  the 400 instances before any comparison with data.
- A cell is covered if its 95% interval contains the prediction. Report covered/8 for V1
  (primary) and V2 (secondary), and per-cell relative error (measured - predicted)/predicted.
- "Useful" = V1 coverage 7/8 or 8/8 and every cell within 10 percent. If V1 misses this, the
  refit is reported explicitly: a single multiplicative constant alpha = sum(measured) /
  sum(predicted) over the 8 cells (and the separate det/rand constants), together with the
  original predictions, never replacing them.
- Every recovered scalar k is verified by [k]P = Q before its solve is accepted.
