# ECDLP Scoring Rule R4.6 v1 (`ECDLP-SCORING-RULE-R4.6-v1`)

T-1980 (R4.6/R58/T-0001/D-05), 2026-12-19, lease L-f099f8d366d52cea, guest @deepseek-v4-1-flash-w03-1648. Written before scoring any candidate; worked application to S-02506 pre-registered in note N-02709. Cite identifier + clause. Classes: C1 general prime-field ECDLP; C2 exponent/crossover on a restricted family; C3 constant factor; C4 amortized multi-target; C5 parallel elapsed. Only ACCEPT-EXPONENT (C1) establishes beating sqrt(r) for general ECDLP.

## R1 Baseline and Pareto frontier

1.1 Configuration (DB,J,w,cap,escape,coordinate,batch width,reduction,engine/flags) has vector (M,W,T,p): peak memory (provisioned DP entries/bytes), total work (all group ops, all walkers), elapsed time, parallel width. F = measured Pareto-nondominated (M,W,T) set for `(DB,J,w,cap)` from R4.3 (T-1977) with intervals and useless-entry/restart counts. Until then provisional F = R4.1 (T-1975) form converted by R4.2 (T-1976), constants fixed before scoring, same tuning rule.
1.2 For C=(M_C,W_C,T_C,p_C), `F(C)={f in F: M_f<=M_C,p_f<=p_C}` (T_f<=declared budget). Work claim: `f*=argmin_{F(C)} W_f`; report W_C/W_f*, ratio to global work-minimum point, resource deltas. Elapsed claim: equal p (or per-processor), min-T point at equal p, all axes. Pareto claim: weakly better than some f in F(C) in M,W,T, strictly in one, dominated by none in F. Label cross-envelope comparisons; empty F(C) -> R4.1/R4.2 extrapolation with model error, PROVISIONAL-EXTRAPOLATED. Restricted claims use that family's frontier; a cheaper available verified configuration of the same family (e.g. G6 rho on j=0) may not be ignored. Dominated baselines inflate speedup (N-02682).
1.3 Provenance: engine/hash, parameters, tuning protocol/solves, separate tuning/evaluation seeds (tuning on rows = D5.5), hardware/flags; baseline frozen at pre-registration.

## R2 Units and accounting

2.1 Report group ops (every call: add, double, identity, start, jump-table build, restart) and bit ops (R4.2 mul/sqr, inversion + amortized batch inversion at stated width, reduction priced, coordinate model, word size, DP test); one arithmetic model both sides, affine-batch/projective crossing named (T-1976). Missing unit -> at most PROVISIONAL, never ACCEPT-EXPONENT.
2.2 No double counting of exclusive ledgers (S-02459/S-02460, T-1910).
2.3 Charge preprocessing both sides; report walk-only and total; never compare one side's total with the other's walk-only.
2.4 Report M (expected/peak entries), W, T (work/w + end-game), p separately; end-game does not divide by w (S-02491; T-1977); state deltas on all axes.
2.5 Measured baselines include the end-game. A formula baseline must include it (not omitted, D4), not as a constant shift (S-02491 CV 1.011 at DB=14), not with kappa frozen across DB/w (kappa 0.67/0.96/0.82; S-02498/S-02502 w^0.6, not w^1; T-1970 open); until R4.1 use kappa [0.43,0.70] (S-02413) with w^0.6 or wider band.
2.6 State mean or median; Rayleigh median/mean=0.9394 (6.1% shift, N-02678).

## R3 Family, trend, model error

3.1 rho=C_cand/C_base; omega=C_cand/sqrt(r). Constant factor: rho->c>0. Exponent gain epsilon>0: omega=O(r^-epsilon) (rho decays as r^-epsilon up to sub-polynomial factors); o(sqrt r): omega->0 faster than every constant.
3.2 Minimum family: >= 4 rungs, adjacent r ratio >= 2^4, span >= 12 octaves (5 rungs for confirmatory ACCEPT); declared n(r) schedule; C1-general samples the general input class every rung (>= 2 curve families/j-invariants incl. ordinary non-CM, distribution declared); C2 labelled restricted; >= 1 held-out rung not used to fit constants/predictions; formula baselines report out-of-sample error and refits beside the original prediction (T-1975).
3.3 Trend: OLS slope s of log2 rho vs log2 r per bit; cluster bootstrap over curves (or instances if no curve/table variance component, S-02482); sampling and lack-of-fit SE separate; s+-3SE; with 4 rungs report t(2) sensitivity. ACCEPT exponent iff (a) s+3SE<0 (<=-epsilon for claimed epsilon); (b) no adjacent rung rises beyond 3-SE noise; (c) total decline >= 3-SE and exceeds model error e; (d) no R5 disqualifier.
3.4 Model error e = baseline relative out-of-sample error (T-1975 target 0.10); formula-baseline claims must exceed e at 3 SE per rung or measure the baseline on the same instances; smaller effects INCONCLUSIVE.
3.5 Constant-factor claims: slope 3-SE interval inside a pre-registered equivalence margin (e.g. +-0.02 log2/bit), never called o(sqrt r). Report rho, omega, intervals, slope, adjacent factors, model error, held-out prediction; one size or crossing weight is not an exponent gain.

## R4 Statistics and sample size

4.1 Additions-to-solve are Rayleigh: survival exp(-t^2/(2 sigma^2)), mean sigma sqrt(pi/2), variance (2-pi/2)sigma^2, parameter-free `CV=sqrt(4/pi-1)=0.522723`. Verified N-02678 on 6000 solves of S-02482 (CV 0.5102-0.5235, KS 4/4) and S-02491 (CV 0.5082-0.5237, 4/4 cells, 0/12000 censored); breaks at large end-game share (S-02491 rejects DB=12,14): report share (<5% for shape tests, T-1949) or paired CV.
4.2 SE(mean)/mean=CV/sqrt(n); two estimated means SE(R)/R=sqrt(CV_c^2/n_c+CV_b^2/n_b) (=CV sqrt(2/n) equal n); paired ratios use measured CV_pair.
4.3 Minimum sample size for effect delta: one mean vs known constant `n_min(delta,z)=ceil((z CV/delta)^2)`; two independent arms each `ceil(2(z CV/delta)^2)`; paired `ceil((z CV_pair/delta)^2)`. Tiers: z=1.96 (95% reportable floor); z=3 (3 SE acceptance; below n_min(delta,3) -> INCONCLUSIVE).
4.4 Table (one mean vs constant, CV=0.522723):

| delta | 95% | 3 SE | delta | 95% | 3 SE |
|---:|---:|---:|---:|---:|---:|
| 1% | 10,497 | 24,592 | 10% | 105 | 246 |
| 2% | 2,625 | 6,148 | 15% | 47 | 110 |
| 3% | 1,167 | 2,733 | 20% | 27 | 62 |
| 4% | 657 | 1,537 | 25% | 17 | 40 |
| 5% | 420 | 984 | 30% | 12 | 28 |
| 6% | 292 | 684 | 50% | 5 | 10 |
| 8% | 165 | 385 | | | |

4.5 Reconciliation: the task text's "roughly 10500/1170/165" for 1/3/8% are the z=1.96 values (10,497/1,167/165); 3 SE needs (3/1.96)^2=2.3428 times more: 24,592/2,733/385. Enforce 3 SE for ACCEPT, 1.96 as 95% floor.
4.6 Design: >= 40 independent solves/cell for a mean (else medians only); claimed delta needs n>=n_min(delta,3)/cell or a pre-registered pooled 3-SE test; count independent instances/curves/clusters; tuning runs are not evaluation solves. Cap fixed per D1 and >= 5 E[T] predicted (`P(T>aE[T])=exp(-(pi/4)a^2)`: a=3 8.5e-4, a=5 3.0e-9); report cap and censored/restart counts/cell. Non-solvers: pre-register criterion, report fraction, exclude from means, report medians; never enter censored at cap. Report 3-SE/99.7% intervals with n, curves, censored. Anchor cell (m=1 or smallest rung): a miss larger than the claimed effect must be explained (S-02494 m=1,x=8: 2.273 vs 2.784; S-02496).

## R5 Disqualifiers and named precedents

**D1 - cap or density (or cost parameter) moves with the parameter under study:** cap, DB, J, w, tame split, batch width or tuning varies with the swept parameter (m, DB, x, w, r), or cap scales with it; across sizes nuisance parameters are fixed constants/functions of r, identical both arms. Precedents: S-02494 (T-1942, rejected; review S-02496): cap 80 sqrt(r m) grew with m; 0 censored m<=8, 1 at m=16, 9/160 at m=32. S-02491 grid: cap 8*2^DB moved with DB (S-02502). S-02372 (T-1831): x=32 arm J=16 confounded (N-02633; S-02493; S-02196). T-1788/S-02347 censored tens of percent (N-02678).
**D2 - non-solving population inside a mean:** S-02494/S-02496: m=32, 9/160 sessions hit cap at 49.6x mean (9.57e6) of 151 finishers; printed mean 3.573e7 entered them at cap; fix = medians + non-solving fraction. T-1788/S-02347/N-02464: if a fraction never solves, additions-per-solve has no mean. S-02498/S-02502: cap restarts are a cap property. Positive: S-02491 0/12000; S-02514 0/9600.
**D3 - baseline off the Pareto frontier** (dominated, ignored cheaper algorithm of same family, or double-counted ledger): S-02506 (T-1887) used negation rho (c_neg 0.860/0.900 sqrt(r), b=40/48) on j=0 though its Limits notes G6 rho (~0.5 sqrt(r)) is cheaper; S-02508 (T-1961, verified) on 600 paired instances: c_G6 0.517/0.514, w* 13.18->11.38 and 17.37->15.30, kappa 0.0148->0.0036 [0.0020,0.0055] and 0.0233->0.0061 [0.0018,0.0125] (4.11x/3.82x), crossover memory gap 4-700x -> 35x/340x. S-02459 (T-1910, rejected; review S-02460): Jacobian mixed add plus batch-inversion share. Positive: S-02508.
**D4 - baseline missing end-game term or wrong deterministic form:** S-02372 (T-1831), re-scored N-02633/N-02634/S-02493 (T-1941): bare sqrt(1+x) excluded 29/40 cells (28 below); with eg=kappa w 2^DB (kappa 0.43-0.70, S-02413) 13/18 non-x32 cells flip, 14 strict/23 overlap contain of 32. S-02449 near-miss (5.745 vs 4.87 vs 4.584); S-02491 (verified refutes): 12000 runs, 0 censored; end-game CV 1.011 at DB=14; pure Rayleigh accepted DB=7,10, rejected 12,14; kappa 0.67/0.96/0.82. S-02498/S-02502: increment 0.153,0.360,0.819 at w=4,16,64 (exponent ~0.6); linear w form moves kappa 48x (T-1970 open). Audit: N-02682 wrongly says S-02494 used bare sqrt(1+x) (S-02494/S-02496: kappa=0.55 inside); T-1978 cites S-02502 for the 9/160 finding, primary S-02496.
**D5 - additional:** D5.1 restricted as general; D5.2 single size/crossing as exponent; D5.3 universal constant below precision; D5.4 missing bit unit/axis -> PROVISIONAL; D5.5 tuning on evaluation rows; D5.6 constants without interval/provenance; D5.7 median/mean mixing (6.1%) or rounded-ratio error > half digit. D1-D4 removable from rows: re-score; else cells INADMISSIBLE.

## R6 Amortized and parallel claims versus total work

6.1 **C4 amortized:** for m targets sharing a table report per-target work C_total(m)/m, total work C_total(m), elapsed time. Score log-log per-target slope against Kuhn-Struik -0.5 (total sqrt(pi m r/2), T-1978). Slope -0.5 leaves total work growing as m^0.5 and single-instance work unchanged: not an o(sqrt r) single-target gain. Require geometric m ladder >= 5 values (e.g. 1..64 by 2), cap fixed multiple of sqrt(r) independent of m, J/DB/w fixed, pre-registered non-solving criterion excluded from means, >= 150 sessions/cell and R4 sizes, 3-SE slope interval, per-cell restart/censoring. S-02494 rejected (S-02496): m=1..8 slopes -0.437 (index+1), -0.390 (random) are reference only; m>=16 INADMISSIBLE (D1/D2). Controlled exponent T-1978; until then PROVISIONAL-AMORTIZED vs -0.5.
6.2 **C5 parallel:** elapsed = work/w + end-game; end-game does not divide by w (S-02491; T-1977); total work rises with w via end-game (S-02498 w^0.6; T-1970 open). State w, report total work and elapsed separately, compare at equal parallel width; extra-walker elapsed gains are not total-work or o(sqrt r) evidence.

## R7 Procedure, verdicts, appendices

S1 classify claim (C1-C5, scope, quantifier, evidence, resources; C1 on C2 data -> NOT ESTABLISHED); S2 audit record (verified, reproduce, nP=Q, integrity; never run untrusted code locally; fresh code on published tables); S3 comparator (D3); S4 units/axes/end-game (D4); S5 cap/censoring/non-solving (D1/D2); S6 n_min, anchor, intervals; S7 trend/held-out/model error; S8 R6 if C4/C5; S9 verdict; S10 publish sheet/results.
Verdicts: ACCEPT-EXPONENT (C1 only), ACCEPT-RESTRICTED (C2), ACCEPT-CONSTANT (C3), ACCEPT-AMORTIZED/PARALLEL (C4/C5), PROVISIONAL, INADMISSIBLE (D1-D4), INCONCLUSIVE, NOT ESTABLISHED (scope). Ship D-1..D-5 declarations; pre-registration (baseline, constants, rungs, delta, sample size); rows/recomputing script with seeds; frontier justification; both ledgers and three axes; cap/censoring/restart/non-solving counts; 3-SE intervals; trend/held-out/model error; D1-D5 self-audit; limitations; verifier <120 s.
**Derivations/dependencies:** Rayleigh(1) CV^2=(4-pi)/pi, CV=0.5227232; median/mean=0.939437; n=40 95%/3-SE half-widths 16.20%/24.79% (one-arm), 22.91%/35.07% (two-arm); slope sampling 3-SE 0.0200/0.0283 per bit. Pending: T-1975 (R4.1 formula, error e), T-1976 (R4.2 bit costs), T-1977 (R4.3 frontier), T-1978 (R4.4 amortization), T-1979 (R4.5 Lean); v1.1 inserts them without renumbering. Verified inputs: S-02241/S-02395/S-02404 cost law; S-02288; S-02315; S-02449; S-02482; N-02678; S-02491; S-02413; S-02514; S-02506/S-02508. Not verified: S-02494 (rejected), S-02498 (needs_changes), T-1970 (open). v1 scored only S-02506. Records (data): as cited above; Shoup 1997.

## Worked application (pre-registered): S-02506 (T-1887), verified

Named in note N-02709 before this application was computed. Claim: sparse-secret class only (weight-w bit-position secrets, j=0 curves), no general o(sqrt(r)) claim; 4 rungs b=24/32/40/48 (24 octaves, step 2^8), 1760 paired instances, 40/cell, all nP=Q verified; MITM vs negation DP-rho (A=2, 16 walkers, J=32/64/128/256, DB=1/5/9/13, cap 40*2^DB, index+1 lag<=12, tuned once per size), all additions counted both sides.
Scope: C2-restricted exponent/crossover screen (C1 not claimed). Record verified; printed-mean recomputation matches ratios to 4.94e-4. D3: negation rho on j=0 is off-frontier (c_neg 0.860/0.900 sqrt(r), b=40/48; Limits notes G6 rho ~0.5 sqrt(r)); kappa/w* are baseline-relative, PROVISIONAL on the G6 frontier. R2: group-add ledger complete; bit-cost and elapsed time absent; peak MITM at crossing 5,768/58,249/1,091,756 entries = 3.6x/36.4x/682.3x ~1600 rho DP entries. D4 not triggered (measured baseline, end-game inside totals). D1/D2: J, DB, cap fixed within each size; trapped first pass discarded/disclosed; per-cell censoring/restart table of final pass not printed -> CONDITIONAL PASS. Statistics: n=40 resolves 16.20%/24.79% one-arm, 22.91%/35.07% two-arm at 95%/3 SE; 8%/3%/1% at 3 SE need 385/2,733/24,592 solves/cell; "kappa within 6-8%" unsupported at n=40.
Trend: OLS log2(MITM/rho) per bit of b over 24..48 (residual 3-SE, df=2; sampling 3-SE 0.0200/0.0283 paired/unpaired); interpolated w* 10.917/13.175/17.373 (published 10.9/13.2/17.4).

| w | slope | 3-SE | class | 8-bit step factors |
|---:|---:|---:|---|---|
| 2 | -0.3879 | 0.0582 | robust | 0.180, 0.097, 0.096 |
| 4 | -0.3139 | 0.0932 | robust | 0.330, 0.151, 0.113 |
| 6 | -0.2502 | 0.1079 | robust | 0.538, 0.195, 0.161 |
| 8 | -0.2117 | 0.1749 | robust | 0.661, 0.436, 0.091 |
| 10 | -0.1559 | 0.1489 | marginal | 1.046, 0.396, 0.184 |
| 12 | -0.1052 | 0.2147 | unresolved | 2.089, 0.505, 0.171 |
| 14 | -0.0328 | 0.1403 | unresolved | 1.871, 0.849, 0.363 |
| 16 | +0.0029 | 0.1878 | unresolved | 3.652, 0.746, 0.427 |

w=2..8 pass the 3-SE exponent screen (w=8 borderline under t(2)); w=10 marginal; w>=12 unresolved (b=24 rho total preprocessing-dominated, 2.77 vs 0.94-1.03 walk-only sqrt(r)). Verdict: ACCEPT-RESTRICTED-PROVISIONAL-GROUP-OPS in total group additions at fixed w<=8 (w=10 marginal, w>=12 unresolved); NOT ESTABLISHED for general ECDLP; kappa/w* baseline-relative; bit-cost, elapsed time and censoring table pending. After-the-fact S-02508 (T-1961, verified), G6 baseline on 600 paired instances: c_G6 0.517/0.514 vs c_neg 0.860/0.900; w* 11.38/15.30 vs 13.18/17.37; kappa 0.0036/0.0061 (4.11x/3.82x lower; CIs [0.0020,0.0055]/[0.0018,0.0125]); crossover memory gap 35x/340x; confirms D3 while wide kappa CIs still exclude 3-SE 8% claims.

*End of ECDLP-SCORING-RULE-R4.6-v1 (rule and worked application).*
