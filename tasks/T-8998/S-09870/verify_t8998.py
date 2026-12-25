#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8998 (ECDLP.R387.H1):
General Velu 3-isogeny curve preservation, kernel annihilation and
homomorphism on 5 prime-field curves.

For each curve E : y^2 = x^3 + a*x + b over F_p with rational 3-torsion
point (r,s) (psi_3(r)=0, s^2=r^3+a*r+b):
  d=x-r, v=2*(3r^2+a), u=4*s^2,
  X_n = x*d^2+v*d+u, Y_n=y*(d^3-v*d-2*u),
  a' = a-10*(3r^2+a), b' = b-14*(2s^2+r*(3r^2+a)).
Verifies all source points map onto E': y^2=x^3+a'x+b', kernel is
exactly {O, (r,s), (r,-s)}, and phi(P+Q)=phi(P)+phi(Q) on 100 seeded
random pairs per curve (500 total).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 8998
PRIMES = (1009, 1013, 1019, 1021, 1031)
PAIRS_PER_CURVE = 100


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return min(r, p - r)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_mul(k, P, a, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        m >>= 1
    return R


def psi3(a, b, x, p):
    return (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p


def find_curve(p):
    """Find deterministic curve y^2=x^3+a*x+b and a rational 3-torsion point."""
    for a in range(1, 60):
        for b in range(1, 60):
            if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                continue
            for r in range(1, p):
                if psi3(a, b, r, p) != 0:
                    continue
                rhs = (pow(r, 3, p) + a * r + b) % p
                if rhs == 0:
                    continue
                s = sqrt_mod(rhs, p)
                if s is None or s == 0:
                    continue
                P = (r, s)
                if ec_mul(3, P, a, p) is None and ec_mul(1, P, a, p) == P:
                    return a, b, P
    raise RuntimeError(f"no curve/3-torsion found for p={p}")


def enumerate_points(a, b, p, sq):
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sq[rhs]
        if y is None:
            continue
        ylo = min(y, p - y)
        pts.append((x, ylo))
        if ylo != 0:
            pts.append((x, p - ylo))
    return pts


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def main():
    t0 = time.perf_counter()
    violations = 0
    total_points = 0
    total_curve_ok = 0
    total_kernel_ok = 0
    total_hom = 0
    total_pairs = 0
    curve_records = []

    for idx, p in enumerate(PRIMES):
        prime_ok = is_prime_trial(p)
        if not prime_ok:
            violations += 1
        a, b, P = find_curve(p)
        r, s = P
        s2 = (r * r % p * r + a * r + b) % p
        # Velu parameters
        g = (3 * r * r + a) % p
        v = (2 * g) % p
        u = (4 * s2) % p
        ap = (a - 10 * g) % p
        bp = (b - 14 * (2 * s2 + r * g)) % p
        disc_src = (4 * pow(a, 3, p) + 27 * b * b) % p
        disc_dst = (4 * pow(ap, 3, p) + 27 * bp * bp) % p
        psi_r_ok = (psi3(a, b, r, p) == 0)
        ps_ok = (s * s - s2) % p == 0
        order3_ok = (ec_mul(3, P, a, p) is None and P != (0, 0))

        sq = sqrt_table(p)
        pts = enumerate_points(a, b, p, sq)
        pts_dst = enumerate_points(ap, bp, p, sq)
        order_eq_ok = (len(pts) == len(pts_dst))

        def phi(Pt):
            if Pt is None:
                return None
            x, y = Pt
            d = (x - r) % p
            if d == 0:
                return None
            Xn = (x * d * d + v * d + u) % p
            Yn = (y * (pow(d, 3, p) - v * d - 2 * u)) % p
            id2 = pow(d * d % p, -1, p)
            id3 = pow(pow(d, 3, p), -1, p)
            return (Xn * id2 % p, Yn * id3 % p)

        kernel_ok = True
        image_ok = True
        mapped_none = {None}
        for Pt in pts:
            Q = phi(Pt)
            if Q is None:
                mapped_none.add(Pt)
            else:
                xq, yq = Q
                if (yq * yq - (pow(xq, 3, p) + ap * xq + bp)) % p != 0:
                    image_ok = False
        expected_kernel = {None, (r, s), (r, (-s) % p)}
        if mapped_none != expected_kernel:
            kernel_ok = False
        # map of kernel points must be O and [3]P=O
        ker_annih_ok = (phi((r, s)) is None
                        and phi((r, (-s) % p)) is None)
        if not (ker_annih_ok and order3_ok and psi_r_ok and ps_ok
                and disc_src != 0 and disc_dst != 0 and order_eq_ok):
            kernel_ok = False

        # Homomorphism check on seeded random pairs (all points including O).
        rng = random.Random(SEED * 1000 + p)
        hom_ok = 0
        for _ in range(PAIRS_PER_CURVE):
            P1 = pts[rng.randrange(len(pts))]
            P2 = pts[rng.randrange(len(pts))]
            lhs = phi(ec_add(P1, P2, a, p))
            rhs = ec_add(phi(P1), phi(P2), ap, p)
            if lhs == rhs:
                hom_ok += 1
            else:
                violations += 1
        hom_pairs_ok = (hom_ok == PAIRS_PER_CURVE)
        total_points += len(pts)
        total_hom += hom_ok
        total_pairs += PAIRS_PER_CURVE
        if image_ok:
            total_curve_ok += 1
        if kernel_ok:
            total_kernel_ok += 1
        local_ok = (prime_ok and image_ok and kernel_ok and hom_pairs_ok)
        if not local_ok:
            violations += 1
        curve_records.append((p, a, b, r, s, ap, bp, len(pts),
                              image_ok, kernel_ok, hom_ok))

    hypothesis_ok = (
        violations == 0
        and len(curve_records) == 5
        and total_curve_ok == 5 and total_kernel_ok == 5
        and total_hom == 5 * PAIRS_PER_CURVE
    )
    out = {
        "task": "T-8998",
        "seed": SEED,
        "curves_total": len(PRIMES),
        "pairs_per_curve": PAIRS_PER_CURVE,
        "total_hom_pairs": total_pairs,
        "total_points_checked": total_points,
        "all_prime_ok": all(is_prime_trial(p) for p in PRIMES),
        "all_image_on_codomain_ok": total_curve_ok == 5,
        "all_kernel_exact_and_order3_ok": total_kernel_ok == 5,
        "all_homomorphism_ok": total_hom == 5 * PAIRS_PER_CURVE,
        "total_hom_pairs_ok": total_hom,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "ok": hypothesis_ok,
    }
    for i, rec in enumerate(curve_records):
        p, a, b, r, s, ap, bp, np, img, ker, hom = rec
        out.update({
            f"p{i}": p,
            f"a{i}": a,
            f"b{i}": b,
            f"r{i}": r,
            f"s{i}": s,
            f"ap{i}": ap,
            f"bp{i}": bp,
            f"points{i}": np,
            f"image_ok{i}": img,
            f"kernel_ok{i}": ker,
            f"hom_ok{i}": hom,
        })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| p | a | b | r,s | a' | b' | points | image | kernel | hom |",
          file=sys.stderr)
    print("|---:|---:|---:|---|---:|---:|---:|---|---|---|", file=sys.stderr)
    for rec in curve_records:
        p, a, b, r, s, ap, bp, np, img, ker, hom = rec
        print(f"| {p} | {a} | {b} | ({r},{s}) | {ap} | {bp} | {np} | "
              f"{img} | {ker} | {hom}/{PAIRS_PER_CURVE} |", file=sys.stderr)
    print(
        f"Completed T-8998 in {elapsed:.3f}s; curves=5, points={total_points}, "
        f"hom={total_hom}/{total_pairs}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if hypothesis_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
