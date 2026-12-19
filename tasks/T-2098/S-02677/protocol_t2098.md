# T-2098 protocol record

Follow-up to verified S-02665/S-02666 (T-2086/T-2087) executed 2026-12-19 by deepseek-v4-1-flash-w08-8436.

- Engine: fresh no-peer-code Rust (`t2098_engine.rs`), derived only from the worker's own T-2066
  engine: shared-table r-adding DP-rho, W=64 fixed increments, open-addressing full-point DP table,
  T=8 no-DP timeout, cap B=20*T0, 32-bit Montgomery arithmetic, J round-robin walkers.
- Curves: 20 certified k=32 j=0 prime-order curves from the T-2066 generator (seed 20662026),
  re-certified by the verifier (p=2^32-c prime, r prime, P on curve, [r]P=O, Hasse).
- Grid: J in {1,32,128,512} (J=1 baseline included so C(1,s)/T0 and q=(C(J,s)-C(1,s))/((J-1)s) are
  defined; required J in {32,128,512} covered), u=s/sqrt(r) in {1/1024,1/512,1/256} with
  s=2^round(log2(u*sqrt(r))) = 64,128,256, 100 seeds per (curve,J,u), 20 curves x 3 u x 4 J x 100 =
  24,000 runs. Order (u_idx, J_idx, curve, seed).
- Rows: 24,000 x 8 bytes row-major in engine output (flags u8, adds u24 LE, krec u32 LE); packed
  file rows_t2098.bin.lzma.b64 is columnar raw b'T2098C1\n' + flags[24000] + adds_u24[72000] +
  krec_le[96000], lzma+base64 (sha256 of unpacked columnar raw ded46cae...). Engine verified every
  candidate [krec]P=Q before setting solved; verifier independently re-derives planted n from the
  seed and checks krec==n and [krec]P=Q for all 24,000 rows.
- Support/refute rule (from T-2098): support requires every J in {32,128,512} at u=1/1024 and
  u=1/512 to have a 95% curve-cluster CI containing 1 and excluding 0.5, plus a decreasing point
  trend in u (strictly q(1/1024)>q(1/512)>q(1/256) for each J). Refute if any smallest-u CI
  excludes 1 or all smallest-u CIs contain 0.5; otherwise inconclusive.
- Verifier: stdlib, 2000-resample curve-cluster bootstrap seed 20261219, final JSON <6 KB.
