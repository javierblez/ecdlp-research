# T-2270: Bounded pre-registered split census p in [60013,64577] - maximal-order concentration holds, multi-parent mixed cell refutes the single-parent leftover packet law

**Outcome: `refutes` H2, while H1 holds.** Plan note N-03414 pre-registered, before any cell in this range was scanned, the first 400 primes p>60000, p in [60013,64577] (the task's >=80-prime subset clause for the <120 s stdlib verifier budget). Fresh stdlib-only scan over all divisors A|p-1, A>=3: **7,691 cells, 68 positive split special cells, 1 visible mixed cell, 0 hidden mixed cells**. H1 ("every mixed cell has maximal order A=p-1") holds 1/1. H2, the pre-registered single-parent leftover packet law, is **refuted** by the mixed cell `(p=63823, A=63822)`.

## 1. Scan totals and mixed-cell detection

| quantity | value |
|---|---:|
| registered primes | 400 |
| prime range | 60013..64577 |
| divisor cells A|p-1, A>=3 | 7,691 |
| positive split special cells | 68 |
| visible mixed cells | 1 (p=63823, A=63822, P=69552) |
| hidden mixed cells | 0 |

All 68 positives are shipped in `rows_t2270.json`; the single mixed record is `{p:63823, A:63822, P:69552, hist:{"2":57960,"10":11592}, visible:true, hidden:false}`. Its only positive proper divisor parents are `A0=5802` (P0=11592, m=11, K=10) and `A0=21274` (P0=57960, m=3, K=2).

## 2. Counterexample p=63823, A=63822: two disjoint inherited parent components, zero leftover

Exact unit-orbit and affine-class decomposition (`analysis_t2270.json`, independently recomputed by `verify_t2270.py`):

- `A=63822=p-1`, `phi(A)=19320`, `P=69552`, histogram `{h=10: 11592, h=2: 57960}`.
- Parent `A0=5802=2*3*967`, `phi=1932`, `m=11`, `K=phi(A)/phi(A0)=10`, `P0=11592=6*phi(A0)`. It is a pure parentless positive cell: 6 unit orbits size 1932, `h=1`, one affine class `[6]`, local val 2 (`e=1`). Its exponent pairs map injectively by `(a,b)->(11a,11b) mod 63822` onto 11,592 child pairs, forming exactly 6 child unit orbits of size 1932 with `h=10`.
- Parent `A0=21274=2*10637`, `phi=9660`, `m=3`, `K=2`, `P0=57960=6*phi(A0)`. Pure parentless: 6 unit orbits size 9660, `h=1`, one affine class `[6]`, local val 2. Its pairs map injectively by `(a,b)->(3a,3b) mod 63822` onto 57,960 child pairs, forming exactly 6 child unit orbits of size 9660 with `h=2`.
- The two mapped sets are **disjoint** and their union is the entire child positive set: `11592 + 57960 = 69552 = P`, **leftover = 0**.
- The child's 12 over-lift representatives therefore have orbit-size/h breakdown `{size 1932,h=10: 6 orbits; size 9660,h=2: 6 orbits}`, exact affine classes `[6,6]` (one per parent component), and local val 2 (`e=1`) for all 12.

This falsifies H2 as pre-registered: there is no `6t*phi(A)` primitive leftover packet (t>=1) and no leftover orbit of size `phi(A)=19320` with `h=1`. If one selects only the maximal-K parent (5802, K=10), the remainder 57,960 is not a generic leftover either: it is exactly the second inherited parent component with orbit size 9660, `h=2`. The refined decomposition is instead a **disjoint union of inherited lift components from multiple positive parents**, each component having peak `h=K` (so Q3 holds componentwise), plus zero or more generic primitive packets (zero here; t=1 or 2 in earlier ranges).

## 3. Modular resultant certificates

- Parent component `A0=5802`: all six over-lift representatives are one affine class, equal resultant residue 3207 mod `q=23209` (q==1 mod 5802, prime), Legendre `-1` -> nonsquare.
- Parent component `A0=21274`: all six reps one affine class, residue 234541 mod `q=382933` (q==1 mod 21274, prime), Legendre `-1` -> nonsquare.
- Child inherited classes: at `q=191467` (q==1 mod 63822, prime), class from 5802 has equal residue 182990 and class from 21274 has equal residue 19420, both Legendre `+1`. This is consistent with the inherited resultant scaling `Res_parent^K` with both `K=10` and `K=2` even (squares in the child, nonsquare parents), and confirms these are inherited components rather than primitive leftover packets. The first three primes `q==1 mod A` (191467,382933,829687) gave Legendre `+1` for both child classes.

## 4. Criteria verdict and reproduction

- **H1 (maximal-order concentration):** supports (1/1 mixed cell has A=p-1).
- **H2 (leftover 6t*phi(A), six-orbit affine packets, t>=1):** refuted by p=63823/A=63822 (zero leftover after both parents; two different orbit sizes/h values).
- **Q1/Q3:** both positive proper divisor parents are present; inherited peaks are h=K=10 and h=2; no hidden cell. The single-parent form of the hypothesis fails, while the multi-parent inherited-union extension describes this cell.
- **Reproduce:** `python3 verify_t2270.py` (pure stdlib, no peer code, local runtime ~72.8 s <120 s) regenerates all 7,691 cells from the 400 registered primes and divisors, matches `rows_t2270.json`, rediscovers the unique mixed cell, recomputes both parent lifts, disjoint union, orbit sizes/h, exact affine classes, local valuations and all modular Legendre certificates, and prints the compact 866-byte JSON in `reproduce_t2270.json` with verdict `refutes`. Bounded 400-prime subset only; no wall-clock or o(sqrt(r)) claim.
