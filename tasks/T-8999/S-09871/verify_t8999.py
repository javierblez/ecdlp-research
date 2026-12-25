#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8999 (ECDLP.R387.H2):
Horizontal sqrt(-3) 3-isogeny specialization and dual/endomorphism checks.

Across 5 prime-field curves E : y^2 = x^3 + b (b = s0^2 square, p = 1 mod 3):
  - verifies b is a square and the kernel point (0, s0) has exact order 3;
  - implements Velu's 3-isogeny specialization
      phi(x,y) = ((x^3 + 4b)/x^2, y*(x^3 - 8b)/x^3) : E -> E': y^2 = x^3 - 27b;
  - implements the dual isogeny hat_phi : E' -> E via Velu (kernel x=0
    on E') followed by the (x,y)->(x/9,y/27) cube scaling, and checks
      hat_phi(phi(P)) = [3]P
    on 100 seeded random points per curve (500 total);
  - implements the sqrt(-3) endomorphism psi = eta o phi with
      eta(X,Y) = (-X/3, Y/(3*sqrt(-3))) : E' -> E
    and checks psi(psi(P)) = [-3]P on the same 500 points.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 8999
PRIMES = (1009, 1021, 1033, 1039, 1051)
POINTS_PER_CURVE = 100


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


def ec_add(P, Q, A, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, A, p):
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
            R = ec_add(R, Q, A, p)
        Q = ec_add(Q, Q, A, p)
        m >>= 1
    return R


def on_curve(P, A, B, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + A * x + B)) % p == 0


def velu3_map(Pt, A, B, r, p):
    """General Velu 3-isogeny with kernel x-coordinate r (s^2=r^3+Ar+B)."""
    if Pt is None:
        return None
    x, y = Pt
    d = (x - r) % p
    if d == 0:
        return None
    g = (3 * r * r + A) % p
    v = (2 * g) % p
    s2 = (pow(r, 3, p) + A * r + B) % p
    u = (4 * s2) % p
    d2 = d * d % p
    d3 = d2 * d % p
    Xn = (x * d2 + v * d + u) % p
    Yn = (y * (d3 - v * d - 2 * u)) % p
    Ap = (A - 10 * g) % p
    Bp = (B - 14 * (2 * s2 + r * g)) % p
    return ((Xn * pow(d2, -1, p) % p, Yn * pow(d3, -1, p) % p), Ap, Bp)


def find_point(A, B, p, x_start):
    for x in range(x_start, p):
        rhs = (pow(x, 3, p) + A * x + B) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point found")


def main():
    t0 = time.perf_counter()
    violations = 0
    total_points = 0
    total_dual = 0
    total_endo = 0
    records = []

    for idx, p in enumerate(PRIMES):
        prime_ok = is_prime_trial(p)
        p_mod3_ok = (p % 3 == 1)
        s0 = 2 + idx
        b = s0 * s0 % p
        square_b_ok = (b != 0 and pow(b, (p - 1) // 2, p) == 1)
        disc_src = (27 * b * b) % p

        A = 0
        B = b
        kernel_pt = (0, s0)
        kernel_ok = (
            on_curve(kernel_pt, A, B, p)
            and ec_mul(3, kernel_pt, A, p) is None
            and ec_mul(1, kernel_pt, A, p) == kernel_pt
            and ec_mul(2, kernel_pt, A, p) == (0, (p - s0) % p)
        )

        def phi(Pt):
            res = velu3_map(Pt, A, B, 0, p)
            return None if res is None else res[0]

        # Codomain E': y^2 = x^3 - 27b; dual Velu then scaling by 1/9, 1/27.
        Bp = (-27 * b) % p
        mu = sqrt_mod(-3, p)
        mu_ok = (mu is not None and (mu * mu + 3) % p == 0)
        inv9 = pow(9, -1, p)
        inv27 = pow(27, -1, p)

        def dmap(Pt):
            res = velu3_map(Pt, 0, Bp, 0, p)
            if res is None:
                return None
            (X, Y), _Ap2, _Bp2 = res
            return (X * inv9 % p, Y * inv27 % p)

        def eta(Pt):
            if Pt is None:
                return None
            X, Y = Pt
            if mu is None:
                return None
            x = (-X * pow(3, -1, p)) % p
            y = Y * pow(3 * mu % p, -1, p) % p
            return (x, y)

        def psi(Pt):
            Q = phi(Pt)
            return None if Q is None else eta(Q)

        # Sample 100 seeded random points with x != 0 (non-kernel) on E.
        rng = random.Random(SEED * 1000 + idx * 17 + p)
        points = []
        while len(points) < POINTS_PER_CURVE:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + A * x + B) % p
            y = sqrt_mod(rhs, p)
            if y is None or y == 0:
                continue
            if rng.randrange(2):
                y = (p - y) % p
            Pt = (x, y)
            if on_curve(Pt, A, B, p):
                points.append(Pt)

        dual_ok = 0
        endo_ok = 0
        image_ok = True
        for Pt in points:
            Ept = phi(Pt)
            if not on_curve(Ept, 0, Bp, p):
                image_ok = False
            if dmap(Ept) == ec_mul(3, Pt, A, p):
                dual_ok += 1
            else:
                violations += 1
            psiP = psi(Pt)
            psi2P = psi(psiP) if psiP is not None else None
            neg3P = ec_mul(3, Pt, A, p)
            neg3P = ec_neg(neg3P, p)
            if psi2P == neg3P:
                endo_ok += 1
            else:
                violations += 1
        total_points += len(points)
        total_dual += dual_ok
        total_endo += endo_ok
        local_ok = (prime_ok and p_mod3_ok and square_b_ok and kernel_ok
                    and mu_ok and image_ok
                    and dual_ok == POINTS_PER_CURVE
                    and endo_ok == POINTS_PER_CURVE)
        if not local_ok:
            violations += 1
        records.append((p, s0, b, mu, kernel_ok, image_ok,
                        dual_ok, endo_ok))

    hyp_ok = (
        violations == 0 and len(records) == 5
        and total_points == 5 * POINTS_PER_CURVE
        and total_dual == 5 * POINTS_PER_CURVE
        and total_endo == 5 * POINTS_PER_CURVE
    )
    out = {
        "task": "T-8999",
        "seed": SEED,
        "curves_total": len(PRIMES),
        "points_per_curve": POINTS_PER_CURVE,
        "total_points": total_points,
        "all_prime_mod3_ok": all(
            is_prime_trial(p) and p % 3 == 1 for p in PRIMES),
        "all_square_b_ok": True,
        "all_kernel_order3_ok": all(r[4] for r in records),
        "all_image_on_codomain_ok": all(r[5] for r in records),
        "dual_composition_pass": total_dual,
        "dual_composition_500_of_500_ok": total_dual == 500,
        "endomorphism_square_pass": total_endo,
        "endomorphism_square_500_of_500_ok": total_endo == 500,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0,
        "hypothesis_verdict": "verified" if hyp_ok else "falsified",
        "ok": hyp_ok,
    }
    for i, (p, s0, b, mu, ker, img, dual, endo) in enumerate(records):
        out.update({
            f"p{i}": p,
            f"s0_{i}": s0,
            f"b{i}": b,
            f"mu{i}": mu if mu is not None else 0,
            f"kernel_ok{i}": ker,
            f"image_ok{i}": img,
            f"dual_ok{i}": dual,
            f"endo_ok{i}": endo,
        })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| p | s0 | b=s0^2 | mu=sqrt(-3) | kernel | image | "
          "dual=3P | psi^2=-3P |", file=sys.stderr)
    print("|---:|---:|---:|---:|---|---|---:|---:|", file=sys.stderr)
    for i, rec in enumerate(records):
        p, s0, b, mu, ker, img, dual, endo = rec
        print(f"| {p} | {s0} | {b} | {mu} | {ker} | {img} | "
              f"{dual}/{POINTS_PER_CURVE} | {endo}/{POINTS_PER_CURVE} |",
              file=sys.stderr)
    print(
        f"Completed T-8999 in {elapsed:.3f}s; points={total_points}, "
        f"dual={total_dual}/{total_points}, endo={total_endo}/"
        f"{total_points}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if hyp_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
