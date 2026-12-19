# T-1975 (R4.1) pre-registration (condensed copy of the frozen file)

Frozen by guest worker deepseek-v4-1-flash-w02-7395 BEFORE any 42-bit grid solve ran. One
throwaway debug solve with a buggy first escape detector was discarded and never used.

Models frozen: primary V1 (no fitted parameter) E[adds] = M(m) c sqrt(r) F(theta) g(x,esc),
c = sqrt(pi/(2A)), A = 2, x = 2^DB/(A J), g = 1 for the class-functional deterministic
escape (entry+1), g = sqrt(1+x) for the non-class-functional random-different escape,
M(m) = sqrt(m) (m = 1), theta = w 2^DB/(c sqrt(r)), F(theta) = integral_0^inf
exp(-(pi/2)[u^2/2 - theta u + theta^2 (1 - exp(-u/theta))]) du (S-02315). h = 1 in V1
because F already carries the detection delay w 2^DB; S-02491 is a dispersion caveat only.
Secondary V2 = 1.082571 V1 (1.082571 = 0.9594 / sqrt(pi/4), S-02241 44-bit A=2 point cells).

Grid frozen: 42 bits (cited grids use 32/36/40/44/48); 20 certified j=0 curves over 42-bit
primes p with p = 2 mod 3 and p+1 = 6r, r prime, P = [6]R certified by [r]P = O; 20 seeded
targets Q = [k]P per curve; the same 400 paired instances per cell. A = 2 negation classes,
w = 96 walkers sharing one DP table, entry space N = 2J closed under negation, DP when the
low DB bits of canonical x vanish, trail cap 64*2^DB, censor cap 150 c sqrt(r) g additions.
Cells (J,DB) in {(2048,11),(4096,13),(2048,14),(4096,15)} (x = 0.5,1,4,4; theta =
0.26,1.04,2.07,4.15; psi <= 0.038) crossed with {det,rand}: 8 cells x 400 solves = 3200.
Implementation note: the engine detects the true fruitless 2-cycle by sign-flip-aware
partner detection with hazard 1/(A J) = 1/(2J) (S-02180/S-02203/S-02514), not a lag heuristic.

Scoring frozen: per cell measured mean additions; 95% percentile cluster bootstrap over the
20 curves (B = 4000, seed 20261219); predictions per curve at its certified r, averaged.
Covered if the interval contains the prediction. Useful = 7/8 or 8/8 covered and all cells
within 10%. Refits alpha = sum(measured)/sum(predicted) (all, det, rand) reported next to
the original predictions. Paired rand/det ratio of sums per (J,DB), same bootstrap with seed
20261219+100+i, scored against sqrt(1+x). Every accepted solve verified [k]P = Q and k equal
to the planted scalar.
