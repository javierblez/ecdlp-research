#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9105 (ECDLP.R388.H1):
General Semaev f_3 S3 symmetry and chord-addition vanishing on 5
prime-field short Weierstrass curves (including NIST-form a=-3).

For each curve E_{a,b}: y^2 = x^3 + a*x + b over F_p:
  - enumerates all affine points;
  - samples 500 seeded distinct point pairs (P1,P2) with P1 != +-P2;
  - verifies f3(x(P1), x(P2), x(P1+P2)) == 0 and
    f3(x(P1), x(P2), x(P1-P2)) == 0 mod p;
  - verifies the three-variable S3 symmetry of f3 on evaluated triples.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9105
CURVES = (
    (1009, -3, 5),
    (1013, 1, 1),
    (1019, 0, 7),
    (1021, 2, 3),
    (1031, -3, 3),
)
PAIRS_PER_CURVE = 500


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def enumerate_points(a, b, p, sq):
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sq[rhs]
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def f3(a, b, x1, x2, x3, p):
    return ((x1 - x2) ** 2 * x3 * x3
            - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
            + (x1 * x2 - a) ** 2
            - 4 * b * (x1 + x2)) % p


def main():
    t0 = time.perf_counter()
    violations = 0
    total_pairs = 0
    total_vanish = 0
    total_sym = 0
    records = []
    for idx, (p, a_raw, b) in enumerate(CURVES):
        a = a_raw % p
        prime_ok = is_prime_trial(p)
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        nonsingular = (disc != 0)
        sq = sqrt_table(p)
        pts = enumerate_points(a, b, p, sq)
        npts = len(pts)
        rng = random.Random(SEED * 1000 + idx * 17 + p)
        seen_pairs = set()
        pairs = []
        while len(pairs) < PAIRS_PER_CURVE:
            P1 = pts[rng.randrange(npts)]
            P2 = pts[rng.randrange(npts)]
            if P1 == P2:
                continue
            S = ec_add(P1, P2, a, p)
            # P1 - P2 = P1 + (-P2)
            negP2 = (P2[0], (-P2[1]) % p)
            D = ec_add(P1, negP2, a, p)
            if S is None or D is None:
                continue
            key = (P1, P2)
            if key in seen_pairs:
                continue
            seen_pairs.add(key)
            pairs.append((P1, P2, S, D))
        vanish_ok = 0
        sym_ok = 0
        all_on = True
        for P1, P2, S, D in pairs:
            if P1 not in pts or P2 not in pts:
                all_on = False
            x1, x2 = P1[0], P2[0]
            xp, xm = S[0], D[0]
            if f3(a, b, x1, x2, xp, p) == 0:
                vanish_ok += 1
            else:
                violations += 1
            if f3(a, b, x1, x2, xm, p) == 0:
                vanish_ok += 1
            else:
                violations += 1
            # S3 symmetry: check all 6 permutations of (x1,x2,xp)
            trip = (x1, x2, xp)
            perms = (
                (trip[0], trip[1], trip[2]),
                (trip[0], trip[2], trip[1]),
                (trip[1], trip[0], trip[2]),
                (trip[1], trip[2], trip[0]),
                (trip[2], trip[0], trip[1]),
                (trip[2], trip[1], trip[0]),
            )
            vals = [f3(a, b, pr[0], pr[1], pr[2], p) for pr in perms]
            if all(v == vals[0] for v in vals):
                sym_ok += 1
            else:
                violations += 1
        expected_vanish = 2 * PAIRS_PER_CURVE
        local_ok = (prime_ok and nonsingular and all_on
                    and vanish_ok == expected_vanish
                    and sym_ok == PAIRS_PER_CURVE)
        if not local_ok:
            violations += 1
        total_pairs += len(pairs)
        total_vanish += vanish_ok
        total_sym += sym_ok
        records.append((p, a_raw, a, b, disc, npts, len(pairs),
                        vanish_ok, sym_ok, local_ok))
    hyp_ok = (violations == 0 and len(records) == 5
              and total_pairs == 5 * PAIRS_PER_CURVE
              and total_vanish == 2 * 5 * PAIRS_PER_CURVE
              and total_sym == 5 * PAIRS_PER_CURVE)
    out = {
        "task": "T-9105",
        "seed": SEED,
        "curves_total": len(CURVES),
        "pairs_per_curve": PAIRS_PER_CURVE,
        "total_pairs": total_pairs,
        "all_prime_ok": all(is_prime_trial(c[0]) for c in CURVES),
        "all_nonsingular_ok": all(r[4] != 0 for r in records),
        "includes_nist_a_minus3_count": sum(1 for r in records
                                            if r[1] == -3),
        "total_vanishing_checks": total_vanish,
        "vanishing_checks_total_required": 2 * total_pairs,
        "all_chord_vanishing_ok": total_vanish == 2 * total_pairs,
        "all_s3_symmetry_ok": total_sym == total_pairs,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0,
        "hypothesis_verdict": "verified" if hyp_ok else "falsified",
        "ok": hyp_ok,
    }
    for i, (p, ar, a, b, disc, npts, npairs, van, sym, ok) in enumerate(records):
        out.update({
            f"p{i}": p,
            f"a{i}": ar,
            f"b{i}": b,
            f"points{i}": npts,
            f"pairs{i}": npairs,
            f"vanish_ok{i}": van,
            f"sym_ok{i}": sym,
            f"ok{i}": ok,
        })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| p | a | b | points | pairs | vanish checks | S3 ok | ok |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---:|---|", file=sys.stderr)
    for rec in records:
        p, ar, a, b, disc, npts, npairs, van, sym, ok = rec
        print(f"| {p} | {ar} | {b} | {npts} | {npairs} | {van}/"
              f"{2*npairs} | {sym}/{npairs} | {ok} |", file=sys.stderr)
    print(f"Completed T-9105 in {elapsed:.3f}s; pairs={total_pairs}, "
          f"vanish={total_vanish}/{2*total_pairs}, sym={total_sym}/"
          f"{total_pairs}, verdict={out['hypothesis_verdict']}, "
          f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if hyp_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
