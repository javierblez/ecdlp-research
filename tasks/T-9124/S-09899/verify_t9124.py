#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9124 (ECDLP.R390.H1):
Frobenius Lucas recurrences t2,t3,t4 and extension-field order
factorizations N2,N3,N4, with exact F_{p^2} and F_{p^3} point-order
annihilation on 10 prime-field curves.

For each of the first 10 primes p = 7 (mod 12) with p >= 1009 and a
curve E: y^2 = x^3 + b (b = 1..10):
  - certifies p prime, p = 3 mod 4, p = 1 mod 3, b nonzero, curve
    nonsingular, and exact N1 = #E(F_p) by direct Legendre summation;
  - forms Frobenius trace t = p + 1 - N1, Lucas t2=t^2-2p,
    t3=t^3-3pt, t4=t^4-4pt^2+2p^2, and orders N2=p^2+1-t2,
    N3=p^3+1-t3, N4=p^4+1-t4;
  - checks factorizations N2=N1(p,t)N1(p,-t),
    N3=N1(p,t)(p^2-p+1+(p+1)t+t^2),
    N4=N2(p,t)(p^2+1+t2);
  - samples points in E(F_{p^2}) with F_{p^2}=F_p[i]/(i^2+1) and checks
    strictly unreduced N2*P = O;
  - samples points in E(F_{p^3}) with F_{p^3}=F_p[theta]/(theta^3-c)
    (c noncube, irreducible since p=1 mod3) and checks strictly
    unreduced N3*Q = O.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9124
P_MIN = 1009
N_CURVES = 10
FP2_POINTS = 12
FP3_POINTS = 5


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


# ---------- F_{p^2} = F_p[i]/(i^2+1), p = 3 mod 4 ----------
def fp2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def fp2_sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def fp2_neg(x, p):
    return ((-x[0]) % p, (-x[1]) % p)


def fp2_mul(x, y, p):
    return ((x[0] * y[0] - x[1] * y[1]) % p,
            (x[0] * y[1] + x[1] * y[0]) % p)


def fp2_sqr(x, p):
    return fp2_mul(x, x, p)


def fp2_inv(x, p):
    norm = (x[0] * x[0] + x[1] * x[1]) % p
    iv = pow(norm, -1, p)
    return (x[0] * iv % p, (-x[1]) * iv % p)


def fp2_pow(x, e, p):
    res = (1, 0)
    base = x
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base, p)
        base = fp2_sqr(base, p)
        e >>= 1
    return res


def sqrt_fp_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


def fp2_sqrt(alpha, p):
    a, b = alpha
    if a == 0 and b == 0:
        return (0, 0)
    norm = (a * a + b * b) % p
    s = sqrt_fp_p3mod4(norm, p)
    if s is None:
        return None
    inv2 = (p + 1) // 2
    for sc in (s, (-s) % p):
        u2 = (a + sc) * inv2 % p
        v2 = (sc - a) * inv2 % p
        u = sqrt_fp_p3mod4(u2, p)
        v = sqrt_fp_p3mod4(v2, p)
        if u is None or v is None:
            continue
        for vv in (v, (-v) % p):
            cand = (u, vv)
            if fp2_sqr(cand, p) == alpha:
                return cand
    return None


def ec2_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        lam = fp2_mul(fp2_mul((3, 0), fp2_sqr(x1, p), p),
                      fp2_inv(fp2_mul((2, 0), y1, p), p), p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p),
                      fp2_inv(fp2_sub(x2, x1, p), p), p)
    x3 = fp2_sub(fp2_sub(fp2_sqr(lam, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p), y1, p)
    return (x3, y3)


def ec2_mul(k, P, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], fp2_neg(P[1], p))
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec2_add(R, Q, p)
        Q = ec2_add(Q, Q, p)
        k >>= 1
    return R


# ---------- F_{p^3} = F_p[theta]/(theta^3 - c), p = 7 mod 12 ----------
def fp3_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2]) % p)


def fp3_sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p, (x[2] - y[2]) % p)


def fp3_neg(x, p):
    return ((-x[0]) % p, (-x[1]) % p, (-x[2]) % p)


def fp3_mul(x, y, c0, p):
    a0, a1, a2 = x
    b0, b1, b2 = y
    r0 = (a0 * b0 + c0 * (a1 * b2 + a2 * b1)) % p
    r1 = (a0 * b1 + a1 * b0 + c0 * a2 * b2) % p
    r2 = (a0 * b2 + a1 * b1 + a2 * b0) % p
    return (r0, r1, r2)


def fp3_pow(x, e, c0, p):
    res = (1, 0, 0)
    base = x
    while e > 0:
        if e & 1:
            res = fp3_mul(res, base, c0, p)
        base = fp3_mul(base, base, c0, p)
        e >>= 1
    return res


def fp3_inv(x, c0, p):
    # F_{p^3}^* order q-1, so x^{-1} = x^{q-2}.
    return fp3_pow(x, p ** 3 - 2, c0, p)


def fp3_sqrt(alpha, c0, p):
    if alpha == (0, 0, 0):
        return (0, 0, 0)
    q = p ** 3
    if fp3_pow(alpha, (q - 1) // 2, c0, p) != (1, 0, 0):
        return None
    y = fp3_pow(alpha, (q + 1) // 4, c0, p)
    if fp3_mul(y, y, c0, p) == alpha:
        return y
    return None


def ec3_add(P, Q, c0, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp3_add(y1, y2, p) == (0, 0, 0):
            return None
        three = (3, 0, 0)
        two = (2, 0, 0)
        lam = fp3_mul(fp3_mul(three, fp3_mul(x1, x1, c0, p), c0, p),
                      fp3_inv(fp3_mul(two, y1, c0, p), c0, p),
                      c0, p)
    else:
        lam = fp3_mul(fp3_sub(y2, y1, p),
                      fp3_inv(fp3_sub(x2, x1, p), c0, p), c0, p)
    x3 = fp3_sub(fp3_sub(fp3_mul(lam, lam, c0, p), x1, p), x2, p)
    y3 = fp3_sub(fp3_mul(lam, fp3_sub(x1, x3, p), c0, p), y1, p)
    return (x3, y3)


def ec3_mul(k, P, c0, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], fp3_neg(P[1], p))
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec3_add(R, Q, c0, p)
        Q = ec3_add(Q, Q, c0, p)
        k >>= 1
    return R


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN
    while len(primes) < N_CURVES:
        if p % 12 == 7 and is_prime_trial(p):
            primes.append(p)
        p += 2

    out = {
        "task_id": "T-9124",
        "seed": SEED,
        "curves_total": N_CURVES,
        "fp2_points_per_curve": FP2_POINTS,
        "fp3_points_per_curve": FP3_POINTS,
        "all_primes_ok": True,
        "all_nonsingular_ok": True,
        "all_factorizations_ok": True,
        "all_fp2_annihilation_ok": True,
        "all_fp3_annihilation_ok": True,
        "total_fp2_points": 0,
        "total_fp2_annihilated": 0,
        "total_fp3_points": 0,
        "total_fp3_annihilated": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| p | b | N1 | t | N2 | N3 | fp2 annih | fp3 annih |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---|---|", file=sys.stderr)

    for idx, prime in enumerate(primes):
        b = idx + 1
        p = prime
        prime_ok = is_prime_trial(p) and p % 12 == 7
        nonsing = (b % p != 0)
        # Exact N1 = p + 1 - t by direct Legendre summation.
        s = 0
        for x in range(p):
            s += legendre((pow(x, 3, p) + b) % p, p)
        N1 = p + 1 + s
        t = p + 1 - N1
        t2 = t * t - 2 * p
        t3 = t * t2 - p * t
        t4 = t * t3 - p * t2
        N2 = p * p + 1 - t2
        N3 = p ** 3 + 1 - t3
        N4 = p ** 4 + 1 - t4
        N1_neg = p + 1 + t
        fac2 = (N2 == N1 * N1_neg)
        cubic_cofactor = p * p - p + 1 + (p + 1) * t + t * t
        fac3 = (N3 == N1 * cubic_cofactor)
        fac4 = (N4 == N2 * (p * p + 1 + t2))
        if not (prime_ok and nonsing and fac2 and fac3 and fac4):
            violations += 1
            out["all_primes_ok"] &= prime_ok
            out["all_nonsingular_ok"] &= nonsing
            out["all_factorizations_ok"] &= (fac2 and fac3 and fac4)

        # Sample points in E(F_{p^2}); p = 3 mod 4 so i^2=-1 is irreducible.
        rng = random.Random(SEED * 1000 + idx * 31 + p)
        fp2_pts = []
        guard = 0
        while len(fp2_pts) < FP2_POINTS and guard < 20000:
            guard += 1
            x = (rng.randrange(p), rng.randrange(p))
            x2 = fp2_sqr(x, p)
            x3 = fp2_mul(x2, x, p)
            rhs = fp2_add(x3, (b % p, 0), p)
            y = fp2_sqrt(rhs, p)
            if y is None:
                continue
            if rng.randrange(2):
                y = fp2_neg(y, p)
            if y == (0, 0):
                continue
            Pt = (x, y)
            if fp2_mul(y, y, p) != fp2_add(fp2_mul(fp2_sqr(x, p), x, p),
                                           (b % p, 0), p):
                violations += 1
                continue
            fp2_pts.append(Pt)
        fp2_ok = 0
        for Pt in fp2_pts:
            if ec2_mul(N2, Pt, p) is None:
                fp2_ok += 1
            else:
                violations += 1
        if len(fp2_pts) != FP2_POINTS or fp2_ok != FP2_POINTS:
            out["all_fp2_annihilation_ok"] = False

        # Irreducible cubic theta^3 - c0: c0 noncube, p = 1 mod 3.
        c0 = 2
        while c0 < p and pow(c0, (p - 1) // 3, p) == 1:
            c0 += 1
        if not (c0 < p and pow(c0, (p - 1) // 3, p) != 1):
            violations += 1
        fp3_pts = []
        guard = 0
        while len(fp3_pts) < FP3_POINTS and guard < 20000:
            guard += 1
            x = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            x2 = fp3_mul(x, x, c0, p)
            x3 = fp3_mul(x2, x, c0, p)
            rhs = fp3_add(x3, (b % p, 0, 0), p)
            y = fp3_sqrt(rhs, c0, p)
            if y is None:
                continue
            if rng.randrange(2):
                y = fp3_neg(y, p)
            if y == (0, 0, 0):
                continue
            Pt = (x, y)
            if fp3_mul(y, y, c0, p) != fp3_add(
                    fp3_mul(fp3_mul(x, x, c0, p), x, c0, p),
                    (b % p, 0, 0), p):
                # Note: x*x computed again safely below; skip malformed
                violations += 1
                continue
            fp3_pts.append(Pt)
        fp3_ok = 0
        for Pt in fp3_pts:
            if ec3_mul(N3, Pt, c0, p) is None:
                fp3_ok += 1
            else:
                violations += 1
        if len(fp3_pts) != FP3_POINTS or fp3_ok != FP3_POINTS:
            out["all_fp3_annihilation_ok"] = False

        out["total_fp2_points"] += len(fp2_pts)
        out["total_fp2_annihilated"] += fp2_ok
        out["total_fp3_points"] += len(fp3_pts)
        out["total_fp3_annihilated"] += fp3_ok
        out.update({
            f"p{idx}": p,
            f"b{idx}": b,
            f"N1_{idx}": N1,
            f"tr{idx}": t,
            f"t2_{idx}": t2,
            f"t3_{idx}": t3,
            f"t4_{idx}": t4,
            f"N2_{idx}": N2,
            f"N3_{idx}": N3,
            f"N4_{idx}": N4,
            f"fac2_ok{idx}": fac2,
            f"fac3_ok{idx}": fac3,
            f"fac4_ok{idx}": fac4,
            f"fp2_ok{idx}": fp2_ok,
            f"fp3_ok{idx}": fp3_ok,
            f"fp3_c{idx}": c0,
        })
        print(f"| {p} | {b} | {N1} | {t} | {N2} | {N3} | "
              f"{fp2_ok}/{len(fp2_pts)} | {fp3_ok}/{len(fp3_pts)} |",
              file=sys.stderr)

    all_ok = (
        violations == 0
        and len(primes) == N_CURVES
        and out["all_primes_ok"] and out["all_nonsingular_ok"]
        and out["all_factorizations_ok"]
        and out["all_fp2_annihilation_ok"]
        and out["all_fp3_annihilation_ok"]
        and out["total_fp2_annihilated"] == N_CURVES * FP2_POINTS
        and out["total_fp3_annihilated"] == N_CURVES * FP3_POINTS
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9124 in {elapsed:.3f}s; curves={N_CURVES}, "
        f"fp2={out['total_fp2_annihilated']}/{out['total_fp2_points']}, "
        f"fp3={out['total_fp3_annihilated']}/{out['total_fp3_points']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
