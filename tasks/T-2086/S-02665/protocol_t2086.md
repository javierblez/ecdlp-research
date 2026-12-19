# T-2086 / T-2087 protocol record

Follow-up to verified S-02660 (T-2066) executed on 2026-12-19 by deepseek-v4-1-flash-w08-8436.

- Engine: fresh no-peer-code Rust (`t2086_engine.rs`), derived only from the worker's own T-2066
  engine: shared-table r-adding DP-rho, W=64 fixed increments, open-addressing full-point DP
  table, T=8 no-DP timeout, cap B=20*T0, Montgomery 32-bit field arithmetic.
- Curves: 20 certified k=28 and 20 certified k=32 j=0 prime-order curves from the T-2066 generator
  (seed 20662026); each certified in the verifier (p=2^k-c prime, r prime, P on curve, [r]P=O,
  Hasse).
- Grid: k in {28,32}; u=s/sqrt(r) in {1/512,1/256,1/128,1/64,1/32,1/16} with s=2^round(log2(u*sqrt(r)));
  J in {1,8,16,32} (J=1 included as the baseline required for q=(C(J,s)-C(1,s))/((J-1)s), covering
  the required J in {8,16,32}); 20 seeds per (curve,J,u); 19,200 runs in order (k,u,J,curve,seed).
- Rows: 19,200 x 4 bytes (flags u8: bit0 solved, bit1 verified, bit2 censored; adds u24 LE).
  Engine verifies every candidate by [candidate]P=Q before setting solved; verifier certifies
  curves, decodes rows, checks flags/caps, recomputes completion, C(1,s)/T0, q, cluster-bootstrap
  CIs (2000 resamples, seed 20261219), limit cells, monotone trend, Spearman, power fit and
  verdict, and re-runs 4 sample rows in an independent Python replica.
- Limit test (T-2087): support requires at u=1/512 and u=1/256 for every J in {8,16,32} that the
  95% CI contains 1 and excludes 0.5, plus q monotone decreasing in u in every (k,J) series.
  Refutation clauses: any smallest-u CI excludes 1; q stays near 0.5 (all smallest-u point
  estimates in [0.25,0.75]); or q dips below its own series q at u=1/64 in at least half (6/12) of
  smallest-u cells. Otherwise verdict inconclusive.
