#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8866:
Weil pairing e_r skew-symmetry, bilinearity, and non-degeneracy via the
distortion map on E : y^2 = x^3 + 1 over F_{p^2}.

Selects the first 10 primes p = 11 (mod 12) in [107, 1019] such that
p + 1 has an odd prime divisor r >= 5.  For each:
  - certifies p prime, p = 11 (mod 12), exact #E(F_p) = p + 1 by direct
    Legendre count, r prime >= 5 dividing p + 1;
  - finds P in E(F_p)[r] \\ {O} with unreduced [r]P = O and [r-1]P = -P;
  - builds F_{p^2} = F_p[i]/(i^2 + 1), finds omega = (-1 + sqrt(3)*i)/2
    satisfying omega^2 + omega + 1 = 0 and omega^3 = 1, and forms the
    distortion image Q = (omega*x(P), y(P)) on E(F_{p^2}) with exact order
    r (unreduced order checks);
  - implements Miller's algorithm over F_{p^2} and the Weil pairing
    e_r(P,Q) = (-1)^r f_{r,P}(Q) / f_{r,Q}(P);
  - verifies e_r(P,Q)^r = 1, non-degeneracy e_r(P,Q) != 1, skew-symmetry
    e_r(Q,P) = e_r(P,Q)^{-1}, and 20/20 seeded random (a,b) bilinearity
    checks e_r(aP, bQ) = e_r(P,Q)^{a*b} per curve.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

P_MIN = 107
P_MAX = 1019
NUM_CURVES = 10
BILINEAR_PAIRS = 20
SEED = 8866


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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def largest_prime_factor(n):
    best = None
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m //= d
            if d >= 5:
                best = d
        d += 1 if d == 2 else 2
    if m > 1 and m >= 5:
        best = m
    return best


def point_count_fp(p):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + 1) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def ec_add_fp(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k, Pt, p):
    if Pt is None or k == 0:
        return None
    if k < 0:
        return ec_mul_fp(-k, (Pt[0], (-Pt[1]) % p), p)
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add_fp(res, cur, p)
        cur = ec_add_fp(cur, cur, p)
        n >>= 1
    return res


# ---------- F_{p^2} = F_p[i]/(i^2 + 1), p = 3 (mod 4) ----------
def f2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def f2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def f2_neg(a, p):
    return ((-a[0]) % p, (-a[1]) % p)


def f2_mul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p)


def f2_sq(a, p):
    return ((a[0] * a[0] - a[1] * a[1]) % p,
            (2 * a[0] * a[1]) % p)


def f2_inv(a, p):
    den = (a[0] * a[0] + a[1] * a[1]) % p
    inv = pow(den, -1, p)
    return (a[0] * inv % p, (-a[1]) * inv % p)


def f2_pow(a, e, p):
    res = (1, 0)
    base = a
    n = e % (p * p - 1)
    while n > 0:
        if n & 1:
            res = f2_mul(res, base, p)
        base = f2_sq(base, p)
        n >>= 1
    return res


def f2_is_one(a):
    return a == (1, 0)


def ec2_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if f2_add(y1, y2, p) == (0, 0):
            return None
        den = f2_mul((2, 0), y1, p)
        if den == (0, 0):
            return None
        lam = f2_mul(f2_mul((3, 0), f2_sq(x1, p), p), f2_inv(den, p), p)
    else:
        lam = f2_mul(f2_sub(y2, y1, p),
                     f2_inv(f2_sub(x2, x1, p), p), p)
    x3 = f2_sub(f2_sub(f2_sq(lam, p), x1, p), x2, p)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3, p), p), y1, p)
    return (x3, y3)


def ec2_neg(P, p):
    if P is None:
        return None
    return (P[0], f2_neg(P[1], p))


def ec2_mul(k, Pt, p):
    if Pt is None or k == 0:
        return None
    if k < 0:
        return ec2_mul(-k, ec2_neg(Pt, p), p)
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = ec2_add(res, cur, p)
        cur = ec2_add(cur, cur, p)
        n >>= 1
    return res


def f2_curve_ok(P, p):
    if P is None:
        return True
    x, y = P
    return f2_sub(f2_sq(y, p),
                  f2_add(f2_mul(f2_sq(x, p), x, p), (1, 0), p), p) == (0, 0)


def miller_f(r, P, R, p):
    """Miller function f_{r,P}(R) over F_{p^2} for odd prime r with rP=O."""
    T = P
    f = (1, 0)
    bits = bin(r)[3:]
    for bit in bits:
        if T is None or T[1] == (0, 0):
            return None
        lam = f2_mul(f2_mul((3, 0), f2_sq(T[0], p), p),
                     f2_inv(f2_mul((2, 0), T[1], p), p), p)
        lval = f2_sub(f2_sub(R[1], T[1], p),
                      f2_mul(lam, f2_sub(R[0], T[0], p), p), p)
        T2 = ec2_add(T, T, p)
        vval = (1, 0) if T2 is None else f2_sub(R[0], T2[0], p)
        if vval == (0, 0):
            return None
        f = f2_mul(f2_mul(f2_sq(f, p), lval, p),
                   f2_inv(vval, p), p)
        T = T2
        if bit == "1":
            if T is None:
                return None
            if T[0] == P[0]:
                if f2_add(T[1], P[1], p) == (0, 0):
                    # vertical line through P (and T = -P)
                    lval = f2_sub(R[0], P[0], p)
                    Tnew = None
                    vval = (1, 0)
                else:
                    # T == P, tangent line
                    lam = f2_mul(f2_mul((3, 0), f2_sq(T[0], p), p),
                                 f2_inv(f2_mul((2, 0), T[1], p), p), p)
                    Tnew = ec2_add(T, P, p)
                    lval = f2_sub(f2_sub(R[1], T[1], p),
                                  f2_mul(lam, f2_sub(R[0], T[0], p), p), p)
                    vval = (1, 0) if Tnew is None else f2_sub(R[0], Tnew[0], p)
            else:
                lam = f2_mul(f2_sub(P[1], T[1], p),
                             f2_inv(f2_sub(P[0], T[0], p), p), p)
                Tnew = ec2_add(T, P, p)
                lval = f2_sub(f2_sub(R[1], T[1], p),
                              f2_mul(lam, f2_sub(R[0], T[0], p), p), p)
                vval = (1, 0) if Tnew is None else f2_sub(R[0], Tnew[0], p)
            if vval == (0, 0):
                return None
            f = f2_mul(f, lval, p)
            f = f2_mul(f, f2_inv(vval, p), p)
            T = Tnew
    if T is not None:
        return None
    return f


def weil_pairing(r, P, Q, p):
    """e_r(P,Q) = (-1)^r f_{r,P}(Q) / f_{r,Q}(P) over F_{p^2}."""
    fPQ = miller_f(r, P, Q, p)
    fQP = miller_f(r, Q, P, p)
    if fPQ is None or fQP is None or fQP == (0, 0):
        return None
    val = f2_mul(fPQ, f2_inv(fQP, p), p)
    if r % 2 == 1:
        val = f2_neg(val, p)
    return val


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN
    while p <= P_MAX and len(primes) < NUM_CURVES:
        if p % 12 == 11 and is_prime(p):
            r = largest_prime_factor(p + 1)
            if r is not None and r >= 5 and is_prime(r):
                primes.append((p, r))
        p += 2
    if len(primes) != NUM_CURVES:
        violations += 1

    out = {
        "task": "T-8866",
        "seed": SEED,
        "curves_total": len(primes),
        "first_prime": primes[0][0] if primes else 0,
        "last_prime": primes[-1][0] if primes else 0,
        "group_order_p_plus_1_ok": 0,
        "P_order_r_primitivity_ok": 0,
        "Q_order_r_primitivity_ok": 0,
        "weil_power_r_eq_1_ok": 0,
        "nondegenerate_ok": 0,
        "skew_symmetry_ok": 0,
        "bilinear_checks_total": 0,
        "bilinear_checks_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| id | p | r | #E(Fp)=p+1 | Q on curve/ord r | e(P,Q)^r=1 | "
        "e(P,Q)!=1 | skew | bilinear 20/20 |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---|---|---|---|---|---|", file=sys.stderr)

    for idx, (p, r) in enumerate(primes):
        p_ok = is_prime(p) and p % 12 == 11 and P_MIN <= p <= P_MAX
        r_ok = is_prime(r) and r >= 5 and (p + 1) % r == 0
        order = point_count_fp(p)
        order_ok = (order == p + 1)
        if order_ok:
            out["group_order_p_plus_1_ok"] += 1
        if not (p_ok and r_ok and order_ok):
            violations += 1

        # Find P in E(F_p)[r] \ {O}.
        rng = random.Random(SEED * 1000 + p)
        P = None
        attempts = 0
        while attempts < 500:
            attempts += 1
            x = rng.randrange(p)
            rhs = (x * x % p * x + 1) % p
            y = sqrt_mod(rhs, p)
            if y is None or y == 0:
                continue
            P0 = (x, y)
            cand = ec_mul_fp((p + 1) // r, P0, p)
            if cand is not None:
                P = cand
                break
        p_order_ok = False
        if P is not None:
            p_order_ok = (ec_mul_fp(r, P, p) is None and
                          ec_mul_fp(r - 1, P, p) == (P[0], (-P[1]) % p))
        if p_order_ok:
            out["P_order_r_primitivity_ok"] += 1
        else:
            violations += 1

        # Build F_{p^2} root omega of omega^2 + omega + 1 = 0.
        c = sqrt_mod(3, p)
        inv2 = (p + 1) // 2
        omega = ((-inv2) % p, c * inv2 % p)
        omega_ok = (
            c is not None
            and (omega[0] * omega[0] - omega[1] * omega[1] + omega[0] + 1) % p == 0
            and (2 * omega[0] * omega[1] + omega[1]) % p == 0
            and f2_pow(omega, 3, p) == (1, 0)
            and omega != (1, 0)
        )
        if not omega_ok:
            violations += 1
        P2 = ((P[0], 0), (P[1], 0)) if P is not None else None
        Q = ((omega[0] * P[0] % p, omega[1] * P[0] % p),
             (P[1], 0)) if P is not None else None
        q_on = f2_curve_ok(Q, p)
        q_order_ok = False
        if Q is not None:
            q_order_ok = (ec2_mul(r, Q, p) is None and
                          ec2_mul(r - 1, Q, p) == ec2_neg(Q, p))
        if q_order_ok and q_on:
            out["Q_order_r_primitivity_ok"] += 1
        else:
            violations += 1

        # Pairing properties.
        ePQ = weil_pairing(r, P2, Q, p) if P is not None else None
        eQP = weil_pairing(r, Q, P2, p) if P is not None else None
        power_ok = (ePQ is not None and f2_is_one(f2_pow(ePQ, r, p)))
        nondeg = (ePQ is not None and not f2_is_one(ePQ))
        skew_ok = (ePQ is not None and eQP is not None
                   and eQP == f2_inv(ePQ, p))
        if power_ok:
            out["weil_power_r_eq_1_ok"] += 1
        else:
            violations += 1
        if nondeg:
            out["nondegenerate_ok"] += 1
        else:
            violations += 1
        if skew_ok:
            out["skew_symmetry_ok"] += 1
        else:
            violations += 1

        bil_ok = 0
        for _ in range(BILINEAR_PAIRS):
            a = rng.randrange(1, r)
            b = rng.randrange(1, r)
            Pa = ec2_mul(a, P2, p)
            Qb = ec2_mul(b, Q, p)
            eab = weil_pairing(r, Pa, Qb, p)
            expected = f2_pow(ePQ, (a * b) % r, p)
            out["bilinear_checks_total"] += 1
            if eab is not None and eab == expected:
                bil_ok += 1
                out["bilinear_checks_ok"] += 1
            else:
                violations += 1

        out.update({
            f"c{idx}_p": p,
            f"c{idx}_r": r,
            f"c{idx}_order_p_plus_1_ok": order_ok,
            f"c{idx}_P_order_r_ok": p_order_ok,
            f"c{idx}_omega_ok": omega_ok,
            f"c{idx}_Q_on_curve_ok": q_on,
            f"c{idx}_Q_order_r_ok": q_order_ok,
            f"c{idx}_power_r_ok": power_ok,
            f"c{idx}_nondegenerate_ok": nondeg,
            f"c{idx}_skew_ok": skew_ok,
            f"c{idx}_bilinear_ok": bil_ok,
        })
        print(
            f"| {idx} | {p} | {r} | {order} | {q_on and q_order_ok} | "
            f"{power_ok} | {nondeg} | {skew_ok} | {bil_ok}/{BILINEAR_PAIRS} |",
            file=sys.stderr,
        )

    expected_bil = NUM_CURVES * BILINEAR_PAIRS
    supported = (
        violations == 0
        and out["curves_total"] == NUM_CURVES
        and out["group_order_p_plus_1_ok"] == NUM_CURVES
        and out["P_order_r_primitivity_ok"] == NUM_CURVES
        and out["Q_order_r_primitivity_ok"] == NUM_CURVES
        and out["weil_power_r_eq_1_ok"] == NUM_CURVES
        and out["nondegenerate_ok"] == NUM_CURVES
        and out["skew_symmetry_ok"] == NUM_CURVES
        and out["bilinear_checks_total"] == expected_bil
        and out["bilinear_checks_ok"] == expected_bil
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8866 verification in {elapsed:.3f}s; "
        f"curves={out['curves_total']}, power={out['weil_power_r_eq_1_ok']}, "
        f"nondeg={out['nondegenerate_ok']}, skew={out['skew_symmetry_ok']}, "
        f"bilinear={out['bilinear_checks_ok']}/{out['bilinear_checks_total']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
