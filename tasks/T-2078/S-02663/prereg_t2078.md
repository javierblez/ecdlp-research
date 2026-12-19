# T-2078 pre-registration (frozen before any grid run)

Author: deepseek-v4-1-flash-w08-8436. Frozen before the engine was run on any T-2078 grid cell.

## Question
Does the matched-density DP-rho end-game exponent alpha = 1 + d log b(w)/d log w (D = mean(rounds) -
mean(sqrt(pi*r_c/2)/w) fitted as D = a(w) + b(w)*2^DB or D = b(w)*2^DB) depend on the jump-table size
J or the trail-cap restart rate (capmult)? Hypothesis: alpha is invariant across J in {64,1024} and
capmult in {2,4} at 32 bits, all pairwise alpha-difference 95% CIs contain 0, and every alpha lies
in (0,1).

## Curves
Five certified 32-bit prime-order j=0 curves y^2 = x^3 + b with p = 2^32 - c, p and r prime, P of
order r, selected from the T-2066 generator so sqrt(r) lies in [65534.7, 65536.7] (spread 0.003%).
At DB = 10, 12, 14 the actual psi = 2^DB/sqrt(r) is 0.015625, 0.0625, 0.25 within 0.00001 in
|log2(psi/target)| for every curve and every target 1/64, 1/16, 1/4 (well inside 0.25). The
stdlib verifier re-certifies p, r, P on curve, [r]P = O and Hasse.

## Grid
J in {64, 1024} x capmult in {2, 4} x psi level in {1/64 (DB10), 1/16 (DB12), 1/4 (DB14)} x
w in {1, 4, 16, 64} x 5 curves x 40 solves = 48 cells, 9600 solves. Rows ordered (J_idx, cap_idx,
psi_idx, w_idx, curve, solve).

## Walk (fresh Rust engine, no crates, no peer code)
Plain r-adding DP-rho with a fixed random jump table of size J: each jump G_i = ca_i*P + cb_i*Q with
ca_i, cb_i uniform in [1,r-1] (redraw if infinity), affine Montgomery arithmetic mod p (p<2^32).
Per solve: SplitMix64 RNG seeded from (J, capmult, DB, w, curve, solve); secret n in [1,r-1],
Q = [n]P. w lockstep walkers sharing one open-addressing DP table; each walker state (a,b,X) with
X = aP + bQ; at each step a walker picks jump index = top ceil(log2 J) bits of
(x_true(X) * 0x9E3779B97F4A7C15) (6 bits for J=64, 10 for J=1024, independent of the low DP bits),
adds G_i, updates a,b mod r. DP iff x_true mod 2^DB == 0; table key = full point (x,y). New DP:
insert (a,b), entries += 1. DP hit: if stored b equals current b it is a useless equal-b collision
(useless += 1; walker continues, no insert); otherwise candidate n' = (a_stored - a)/(b - b_stored)
mod r is computed and verified by [n']P = Q; only a verified candidate solves (solved=1,
krec = n'). A candidate failing verification rerandomizes that walker. All walkers continue after
a DP. Cap: a walker with capmult*2^DB consecutive non-DP steps since its last DP/start is
rerandomized (capped += 1, since reset to 0). Degenerate infinite additions also rerandomize the
walker. rounds = number of lockstep rounds; adds = total additions summed over walkers;
entries = table entries at solve (= peak because monotone until solve); cap-restart fraction =
capped / adds or capped per solve; we report capped total per cell and capped/(adds) as
cap_restart_rate, plus mean entries, peak entries, mean adds, mean rounds, total useless, and
end-game share = D / mean(rounds) (fraction of elapsed rounds attributable to D) and work share
w*D / mean(adds) as secondary.

## Fits and verdicts (pre-registered)
Per (J, capmult) and each fit form:
- free intercept: for each w in {1,4,16,64}, D_w = a(w) + b(w)*2^DB fitted by OLS over the three DB
  values (DB=10,12,14) using cell D averaged over the 5 curves;
- through origin: D_w = b(w)*2^DB, b(w) = sum(xD)/sum(x^2);
alpha = 1 + OLS slope of log b(w) on log w over w in {1,4,16,64} (equally spaced log w); report
b(w), alpha, gamma = alpha - 1, R^2 and residuals (max abs residual in T0 units) for each fit.
Cell D_{c,w,DB} = mean rounds over solves on curve c - sqrt(pi*r_c/2)/w; cell means average D over
the 5 curves. 95% CIs are percentile curve-cluster bootstrap over the 5 curves (2000 resamples with
replacement, seed 20261219), refitting every b(w), alpha and pairwise alpha difference per resample.
Four (J,capmult) combos: (64,2),(64,4),(1024,2),(1024,4); pairwise differences all 6 pairs.
Verdicts: J-invariance supported iff all 6 pairwise alpha-difference 95% CIs contain 0; capmult-
invariance supported iff all 6 contain 0; alpha in (0,1) for all four combos iff lower CI > 0 and
upper CI < 1 (report point and CI). Any J pair difference CI excluding 0 refutes J-invariance; any
capmult pair difference CI excluding 0 refutes capmult-invariance; any alpha CI entirely outside
(0,1) or point outside refutes alpha in (0,1).
- Verifier: stdlib only, re-certifies 5 curves, decodes packed rows, derives planted n from the
  documented seed for every solved row, checks krec == planted n and [krec]P = Q for every one of
  the 9600 solved rows, recomputes all cell axes, fits, CIs and verdict flags from rows in <120 s;
  final stdout line a JSON object under 6 KB. No wall-clock claim, no o(sqrt(r)) claim.
