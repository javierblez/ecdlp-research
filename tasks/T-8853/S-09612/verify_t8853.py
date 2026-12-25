#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8853:
Frobenius trace lifting t_n = t_1 t_{n-1} - p t_{n-2} and F_{p^2}
quadratic-twist factorization on 20 explicit prime-order j=0 curves
E_b : y^2 = x^3 + b over primes p = 1 (mod 3) in [1009, 5000].

For each of the 20 deterministically discovered prime-order curves:
  - certifies p prime (p = 1 mod 3) and b nonzero, computes exact base
    order r = #E_b(F_p) by full Legendre point count, and certifies r
    prime;
  - computes t_0=2, t_1=p+1-r, t_n=t_1*t_{n-1}-p*t_{n-2} and
    N_n = p^n+1-t_n for n=1..6, verifies exact N_1 | N_n for n=2..6
    (unreduced integer divisibility);
  - verifies the quadratic-twist identity N_2 = N_1 * N'_1 where
    N'_1 = p+1+t_1 by direct Legendre point count on the explicit
    quadratic twist E_{b'} with b' = b*D^3 mod p for a non-square D;
  - builds F_{p^2} = F_p[w]/(w^2-D), samples 20 seeded points
    P = (x,y) in E_b(F_{p^2}) \\ E_b(F_p) (x not in F_p) with explicit
    F_{p^2} square roots, and verifies N_2 * P = O via unreduced
    F_{p^2} elliptic-curve scalar multiplication.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

TARGET_CURVES = 20
P_MIN = 1009
P_MAX = 5000
POINTS_PER_CURVE = 20
SEED = 8853


def is_prime(n):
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


def legendre_order(p, b):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def find_curves(target):
    curves = []
    for p in range(P_MIN, P_MAX + 1):
        if p % 3 != 1 or not is_prime(p):
            continue
        found = None
        for b in range(1, 80):
            if b % p == 0:
                continue
            r = legendre_order(p, b)
            if is_prime(r):
                found = (p, b, r)
                break
        if found is not None:
            curves.append(found)
            if len(curves) >= target:
                break
    return curves


# ---------- F_{p^2} = F_p[w]/(w^2 - D), D non-square ----------
def f2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def f2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def f2_mul(a, b, p, D):
    return ((a[0] * b[0] + D * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p)


def f2_sq(a, p, D):
    a0, a1 = a
    return ((a0 * a0 + D * a1 * a1) % p, (2 * a0 * a1) % p)


def f2_inv(a, p, D):
    a0, a1 = a
    den = (a0 * a0 - D * a1 * a1) % p
    inv = pow(den, -1, p)
    return (a0 * inv % p, (-a1) * inv % p)


def f2_pow(a, e, p, D):
    r = (1, 0)
    while e:
        if e & 1:
            r = f2_mul(r, a, p, D)
        a = f2_sq(a, p, D)
        e >>= 1
    return r


def f2_sqrt(z, p, D):
    q = p * p
    if z == (0, 0):
        return (0, 0)
    if f2_pow(z, (q - 1) // 2, p, D) != (1, 0):
        return None
    Q = q - 1
    s = 0
    while Q % 2 == 0:
        Q //= 2
        s += 1
    cand = 1
    while True:
        ns = (cand % p, 1)
        if f2_pow(ns, (q - 1) // 2, p, D) == (p - 1, 0):
            break
        cand += 1
    m = s
    c = f2_pow(ns, Q, p, D)
    t = f2_pow(z, Q, p, D)
    r = f2_pow(z, (Q + 1) // 2, p, D)
    while t != (1, 0):
        i = 1
        t2 = f2_sq(t, p, D)
        while t2 != (1, 0):
            t2 = f2_sq(t2, p, D)
            i += 1
        b = f2_pow(c, 1 << (m - i - 1), p, D)
        m = i
        c = f2_sq(b, p, D)
        t = f2_mul(t, c, p, D)
        r = f2_mul(r, b, p, D)
    return r


def ec2_add(A, Bp, p, D):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if f2_add(y1, y2, p) == (0, 0):
            return None
        if y1 == (0, 0):
            return None
        lam = f2_mul(f2_mul((3, 0), f2_sq(x1, p, D), p, D),
                     f2_inv(f2_mul((2, 0), y1, p, D), p, D), p, D)
    else:
        lam = f2_mul(f2_sub(y2, y1, p),
                     f2_inv(f2_sub(x2, x1, p), p, D), p, D)
    x3 = f2_sub(f2_sub(f2_sq(lam, p, D), x1, p), x2, p)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3, p), p, D), y1, p)
    return (x3, y3)


def ec2_mul_unreduced(k, P, p, D):
    res = None
    addend = P
    n = k
    while n > 0:
        if n & 1:
            res = ec2_add(res, addend, p, D)
        addend = ec2_add(addend, addend, p, D)
        n >>= 1
    return res


def find_nonresidue(p):
    D = 2
    while pow(D, (p - 1) // 2, p) != p - 1:
        D += 1
    return D


def main():
    t0 = time.perf_counter()
    violations = 0
    curves = find_curves(TARGET_CURVES)
    if len(curves) != TARGET_CURVES:
        violations += 1

    out = {
        "task": "T-8853",
        "seed": SEED,
        "curves_total": len(curves),
        "points_per_curve": POINTS_PER_CURVE,
        "no_ecdlp_security_claim": True,
    }
    total_div_pairs = 0
    total_div_ok = 0
    total_twist_ok = 0
    total_twist_direct_ok = 0
    total_points = 0
    total_point_order_ok = 0
    total_n2_order_ok = 0

    print("| id | p | b | r | t1 | N2 | twist order | N1|N2..N6 | pts ok |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---:|---|---:|", file=sys.stderr)

    for cid, (p, b, r) in enumerate(curves):
        p_ok = is_prime(p) and (p % 3 == 1) and (P_MIN <= p <= P_MAX)
        b_ok = (b % p != 0)
        r_ok = is_prime(r)
        exact_r = legendre_order(p, b)
        if not (p_ok and b_ok and r_ok and exact_r == r):
            violations += 1
        t1 = p + 1 - r
        ts = [2, t1]
        for _ in range(2, 7):
            ts.append(t1 * ts[-1] - p * ts[-2])
        Ns = [p ** n + 1 - ts[n] for n in range(1, 7)]
        N1 = Ns[0]
        N2 = Ns[1]

        div_ok_all = True
        for n in range(2, 7):
            total_div_pairs += 1
            ok = (Ns[n - 1] % N1 == 0)
            if ok:
                total_div_ok += 1
            else:
                div_ok_all = False
                violations += 1

        # Explicit quadratic twist E_{b d^3} with d non-square
        D = find_nonresidue(p)
        b_tw = b * pow(D, 3, p) % p
        twist_direct = legendre_order(p, b_tw)
        twist_expected = p + 1 + t1
        twist_ok = (twist_direct == twist_expected and N2 == N1 * twist_direct)
        if twist_ok:
            total_twist_ok += 1
            total_twist_direct_ok += 1
        else:
            violations += 1
        n2_order_ok = (N2 == (p + 1 - t1) * (p + 1 + t1))
        if n2_order_ok:
            total_n2_order_ok += 1
        else:
            violations += 1

        rng = random.Random(SEED * 1000 + cid)
        seen_points = set()
        seen_x = set()
        pts_done = 0
        pts_order_ok = 0
        tries = 0
        while len(seen_x) < POINTS_PER_CURVE and tries < 2000:
            tries += 1
            x = (rng.randrange(p), rng.randrange(1, p))
            if x in seen_x:
                continue
            x3 = f2_mul(f2_sq(x, p, D), x, p, D)
            rhs = f2_add(x3, (b, 0), p)
            y = f2_sqrt(rhs, p, D)
            if y is None:
                continue
            if f2_sq(y, p, D) != rhs:
                violations += 1
                continue
            P = (x, y)
            if P in seen_points:
                continue
            seen_x.add(x)
            seen_points.add(P)
            Q = ec2_mul_unreduced(N2, P, p, D)
            pts_done += 1
            total_points += 1
            if Q is None:
                pts_order_ok += 1
                total_point_order_ok += 1
            else:
                violations += 1
        if pts_done != POINTS_PER_CURVE or pts_order_ok != POINTS_PER_CURVE:
            violations += 1
        curve_ok = (
            div_ok_all and twist_ok and n2_order_ok
            and pts_done == POINTS_PER_CURVE
            and pts_order_ok == POINTS_PER_CURVE
        )
        out.update({
            f"c{cid}_p": p,
            f"c{cid}_b": b,
            f"c{cid}_r": r,
            f"c{cid}_r_prime_ok": r_ok,
            f"c{cid}_t1": t1,
            f"c{cid}_N2": N2,
            f"c{cid}_twist_order": twist_direct,
            f"c{cid}_twist_identity_ok": twist_ok,
            f"c{cid}_divisibility_ok": div_ok_all,
            f"c{cid}_points_order_ok": pts_order_ok,
            f"c{cid}_curve_ok": curve_ok,
        })
        print(
            f"| {cid} | {p} | {b} | {r} | {t1} | {N2} | {twist_direct} | "
            f"{div_ok_all} | {pts_order_ok}/{POINTS_PER_CURVE} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and len(curves) == TARGET_CURVES
        and total_div_ok == total_div_pairs
        and total_twist_ok == TARGET_CURVES
        and total_twist_direct_ok == TARGET_CURVES
        and total_n2_order_ok == TARGET_CURVES
        and total_points == TARGET_CURVES * POINTS_PER_CURVE
        and total_point_order_ok == total_points
    )
    out.update({
        "divisibility_pairs_total": total_div_pairs,
        "divisibility_pairs_ok": total_div_ok,
        "twist_identity_curves_ok": total_twist_ok,
        "twist_direct_count_curves_ok": total_twist_direct_ok,
        "n2_factor_identity_curves_ok": total_n2_order_ok,
        "fp2_points_total": total_points,
        "fp2_points_order_ok": total_point_order_ok,
        "all_checks_ok": supported,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "violations": violations,
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8853 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
