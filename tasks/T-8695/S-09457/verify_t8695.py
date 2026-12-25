#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8695 (ECDLP.R378.H2):
Unified twisted Edwards addition curve preservation, associativity, and
commutativity over p in {1009, 2029} and Ed25519.

Curve E_{a,d}: a*x^2 + y^2 = 1 + d*x^2*y^2.
Unified addition:
  X3 = x1*y2 + y1*x2
  Y3 = y1*y2 - a*x1*x2
  D+ = 1 + d*x1*x2*y1*y2
  D- = 1 - d*x1*x2*y1*y2
Affine sum = (X3/D+, Y3/D-).  Curve preservation checks
a*X3^2*D-^2 + Y3^2*D+^2 = D+^2*D-^2 + d*X3^2*Y3^2 (equivalently the affine
result lies on E_{a,d}).  Every tested addition also checks D+, D- != 0.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

ED_P = (1 << 255) - 19
ED_A = ED_P - 1
ED_D = (-121665 * pow(121666, -1, ED_P)) % ED_P
ED_BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
ED_BY = (4 * pow(5, -1, ED_P)) % ED_P
ED_B = (ED_BX, ED_BY)

CURVES = (
    {"name": "p1009", "p": 1009, "a": 1, "d": 11},
    {"name": "p2029", "p": 2029, "a": 1, "d": 2},
)
TRIPLES = 200


def is_prime(n):
    if n < 2:
        return False
    if n < (1 << 40):
        if n % 2 == 0:
            return n == 2
        d = 3
        while d * d <= n:
            if n % d == 0:
                return False
            d += 2
        return True
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n % sp == 0:
            return n == sp
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_table(p):
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, y)
    return sq


def roots(val, p, sq):
    val %= p
    if val not in sq:
        return []
    y = sq[val]
    return [y] if y == 0 else [y, p - y]


def enumerate_points(p, a, d, sq):
    pts = []
    for x in range(p):
        num = (1 - a * x * x) % p
        den = (1 - d * x * x) % p
        if den == 0:
            continue
        y2 = num * pow(den, -1, p) % p
        for y in roots(y2, p, sq):
            pts.append((x, y))
    return pts


def on_curve(P, a, d, p):
    x, y = P
    return (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0


def ed_add(P, Q, a, d, p):
    x1, y1 = P
    x2, y2 = Q
    t = d * x1 * x2 % p * y1 % p * y2 % p
    Dp = (1 + t) % p
    Dm = (1 - t) % p
    if Dp == 0 or Dm == 0:
        return None
    X = (x1 * y2 + y1 * x2) % p
    Y = (y1 * y2 - a * x1 * x2) % p
    return (X * pow(Dp, -1, p) % p, Y * pow(Dm, -1, p) % p)


def ed_neg(P, p):
    return ((-P[0]) % p, P[1])


def check_curve(name, p, a, d, pts, rng, out):
    violations = 0
    a_square_ok = (pow(a % p, (p - 1) // 2, p) == 1)
    d_nonsquare_ok = (pow(d % p, (p - 1) // 2, p) == p - 1)
    if not (is_prime(p) and a_square_ok and d_nonsquare_ok):
        violations += 1
    for P in pts:
        if not on_curve(P, a, d, p):
            violations += 1
    assoc_ok = 0
    comm_ok = 0
    curve_ok = 0
    zero_denoms = 0
    tested = 0
    while tested < TRIPLES:
        P = rng.choice(pts)
        Q = rng.choice(pts)
        R = rng.choice(pts)
        pq = ed_add(P, Q, a, d, p)
        qp = ed_add(Q, P, a, d, p)
        qr = ed_add(Q, R, a, d, p)
        if pq is None or qp is None or qr is None:
            zero_denoms += 1
            violations += 1
            continue
        left = ed_add(pq, R, a, d, p)
        right = ed_add(P, qr, a, d, p)
        if left is None or right is None:
            zero_denoms += 1
            violations += 1
            continue
        tested += 1
        if left == right:
            assoc_ok += 1
        else:
            violations += 1
        if pq == qp:
            comm_ok += 1
        else:
            violations += 1
        if (on_curve(pq, a, d, p) and on_curve(qr, a, d, p)
                and on_curve(left, a, d, p) and on_curve(right, a, d, p)):
            curve_ok += 1
        else:
            violations += 1
    out[f"{name}_triples"] = tested
    out[f"{name}_assoc_ok"] = assoc_ok
    out[f"{name}_comm_ok"] = comm_ok
    out[f"{name}_curve_ok"] = curve_ok
    out[f"{name}_zero_denoms"] = zero_denoms
    out[f"{name}_a_square_ok"] = a_square_ok
    out[f"{name}_d_nonsquare_ok"] = d_nonsquare_ok
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8695",
        "theorem": "ECDLP.R378.H2",
        "triples_per_curve": TRIPLES,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_triples = 0
    total_assoc = 0
    total_comm = 0
    total_curve = 0

    for idx, spec in enumerate(CURVES):
        p, a, d = spec["p"], spec["a"], spec["d"]
        name = spec["name"]
        sq = sqrt_table(p)
        pts = enumerate_points(p, a, d, sq)
        out[f"{name}_affine_points"] = len(pts)
        rng = random.Random(869500 + idx)
        v = check_curve(name, p, a, d, pts, rng, out)
        violations += v
        total_triples += out[f"{name}_triples"]
        total_assoc += out[f"{name}_assoc_ok"]
        total_comm += out[f"{name}_comm_ok"]
        total_curve += out[f"{name}_curve_ok"]

    # Ed25519: p = 2^255 - 19, a = -1 (square mod p), d nonsquare.
    ed_p = ED_P
    ed_a = ED_A
    ed_d = ED_D
    ed_p_prime = is_prime(ed_p)
    ed_a_sq = (pow(ed_a, (ed_p - 1) // 2, ed_p) == 1)
    ed_d_ns = (pow(ed_d, (ed_p - 1) // 2, ed_p) == ed_p - 1)
    ed_base_ok = on_curve(ED_B, ed_a, ed_d, ed_p)
    if not (ed_p_prime and ed_a_sq and ed_d_ns and ed_base_ok):
        violations += 1
    # Point pool: consecutive multiples of basepoint B (24 points).
    pool = []
    cur = (0, 1)
    for _ in range(24):
        cur = ed_add(cur, ED_B, ed_a, ed_d, ed_p)
        if cur is None:
            violations += 1
            break
        pool.append(cur)
        if not on_curve(cur, ed_a, ed_d, ed_p):
            violations += 1
    erng = random.Random(869599)
    ed_assoc = ed_comm = ed_curve = ed_zero = 0
    ed_tested = 0
    while ed_tested < TRIPLES:
        P = erng.choice(pool)
        Q = erng.choice(pool)
        R = erng.choice(pool)
        pq = ed_add(P, Q, ed_a, ed_d, ed_p)
        qp = ed_add(Q, P, ed_a, ed_d, ed_p)
        qr = ed_add(Q, R, ed_a, ed_d, ed_p)
        if pq is None or qp is None or qr is None:
            ed_zero += 1
            violations += 1
            continue
        left = ed_add(pq, R, ed_a, ed_d, ed_p)
        right = ed_add(P, qr, ed_a, ed_d, ed_p)
        if left is None or right is None:
            ed_zero += 1
            violations += 1
            continue
        ed_tested += 1
        if left == right:
            ed_assoc += 1
        else:
            violations += 1
        if pq == qp:
            ed_comm += 1
        else:
            violations += 1
        if (on_curve(pq, ed_a, ed_d, ed_p) and on_curve(qr, ed_a, ed_d, ed_p)
                and on_curve(left, ed_a, ed_d, ed_p)
                and on_curve(right, ed_a, ed_d, ed_p)):
            ed_curve += 1
        else:
            violations += 1

    out.update({
        "ed25519_p_hex": hex(ed_p),
        "ed25519_p_prime_ok": ed_p_prime,
        "ed25519_a_square_ok": ed_a_sq,
        "ed25519_d_nonsquare_ok": ed_d_ns,
        "ed25519_basepoint_on_curve_ok": ed_base_ok,
        "ed25519_pool_points": len(pool),
        "ed25519_triples": ed_tested,
        "ed25519_assoc_ok": ed_assoc,
        "ed25519_comm_ok": ed_comm,
        "ed25519_curve_ok": ed_curve,
        "ed25519_zero_denoms": ed_zero,
    })
    total_triples += ed_tested
    total_assoc += ed_assoc
    total_comm += ed_comm
    total_curve += ed_curve

    out.update({
        "total_triples": total_triples,
        "total_assoc_ok": total_assoc,
        "total_comm_ok": total_comm,
        "total_curve_ok": total_curve,
        "violations": violations,
        "ok": (
            violations == 0
            and total_triples == 3 * TRIPLES
            and total_assoc == total_triples
            and total_comm == total_triples
            and total_curve == total_triples
            and ed_zero == 0
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8695 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
