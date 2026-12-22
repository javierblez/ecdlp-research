#!/usr/bin/env python3
"""T-7420: deterministic 18-bit isogeny-volcano / Velu 3-isogeny invariance check.

Pure Python standard library.  For 15 deterministic 18-bit prime-field curves
(seed 70701) with prime group order r > 2^15 and an F_p-rational cyclic
3-isogeny kernel, the script constructs the Velu 3-isogeny explicitly, verifies
exact group-order preservation, verifies 20 discrete-log transfers per curve,
and compares balanced BSGS operation counts on E versus E'.
"""
import json
import math
import random
import time

# ---------- small deterministic primality and field helpers ----------

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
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


def nextprime(x):
    if x % 2 == 0:
        x += 1
    while not is_prime(x):
        x += 2
    return x


def inv_mod(x, p):
    return pow(x % p, p - 2, p)


def sqrt_mod(n, p):
    """Tonelli-Shanks square root mod odd prime p; returns None if nonresidue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


# ---------- affine elliptic-curve group law (short Weierstrass) ----------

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
        m = ((3 * x1 * x1 + a) * inv_mod(2 * y1, p)) % p
    else:
        m = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    if P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


# ---------- cheap trace computation via Hasse-interval BSGS ----------

def trace_bsgs(p, a, b, rng):
    """Return (trace t, point P) using Shanks-Mestre BSGS in Hasse interval."""
    P = None
    while P is None:
        x = rng.randrange(p)
        v = (x * x % p * x + a * x + b) % p
        if v == 0:
            P = (x, 0)
        else:
            y = sqrt_mod(v, p)
            if y is not None:
                P = (x, y)
    B = 2 * math.isqrt(p) + 2
    m = math.isqrt(2 * B) + 2
    Q = ec_mul(p + 1, P, a, p)
    table = {}
    R = None
    for j in range(m):
        if R not in table:
            table[R] = j
        R = ec_add(R, P, a, p)
    mP = R
    kmin = (-B) // m - 1
    kmax = B // m + 1
    for k in range(kmin, kmax + 1):
        cur = ec_add(Q, ec_mul(-k, mP, a, p), a, p)
        if cur in table:
            t = k * m + table[cur]
            if -B <= t <= B:
                return t, P
    return None, None


# ---------- polynomial gcd helpers for rational-kernel existence ----------

def ptrim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def pmul(f, g, p):
    if not f or not g:
        return []
    r = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                r[i + j] = (r[i + j] + x * y) % p
    return ptrim(r)


def pmod(f, g, p):
    f = f[:]
    dg = len(g) - 1
    inv_lc = inv_mod(g[-1], p)
    while f and len(f) - 1 >= dg:
        c = f[-1] * inv_lc % p
        shift = len(f) - 1 - dg
        if c:
            for i in range(dg + 1):
                f[i + shift] = (f[i + shift] - c * g[i]) % p
        ptrim(f)
    return f


def pgcd(f, g, p):
    while g:
        f, g = g, pmod(f, g, p)
    if f:
        inv_lc = inv_mod(f[-1], p)
        f = [x * inv_lc % p for x in f]
    return f


def ppowmod(base, e, mod, p):
    res = [1]
    while e:
        if e & 1:
            res = pmod(pmul(res, base, p), mod, p)
        base = pmod(pmul(base, base, p), mod, p)
        e >>= 1
    return res


def poly_root_count_evidence(p, f):
    """Degree of gcd(f, x^p - x): number of distinct F_p roots of f."""
    f = ptrim(f[:])
    if len(f) <= 1:
        return 0
    xp = ppowmod([0, 1], p, f, p)
    h = xp[:]
    if len(h) < 2:
        h += [0] * (2 - len(h))
    h[1] = (h[1] - 1) % p
    ptrim(h)
    g = pgcd(f, h, p)
    return max(0, len(g) - 1)


def psi3_poly(p, a, b):
    return [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]


def find_all_psi3_roots(p, a, b):
    # 3*x^4 + 6*a*x^2 + 12*b*x - a^2 == 0 (mod p)
    aa = (a * a) % p
    roots = []
    for x in range(p):
        x2 = x * x % p
        if (3 * x2 * x2 + 6 * a * x2 + 12 * b * x - aa) % p == 0:
            roots.append(x)
    return roots


# ---------- explicit Velu 3-isogeny for kernel {O, (x0, +-y0)} ----------

def velu3_coefficients(p, a, b, x0):
    # D = y0^2 = x0^3 + a*x0 + b (a nonsquare for prime-order curves)
    D = (x0 * x0 % p * x0 + a * x0 + b) % p
    tQ = (3 * x0 * x0 + a) % p
    t_sum = (2 * tQ) % p                       # sum over Q = +-T
    w_sum = (4 * D + 2 * x0 * tQ) % p          # sum (u_Q + x_Q t_Q)
    a2 = (a - 5 * t_sum) % p
    b2 = (b - 7 * w_sum) % p
    return D, a2, b2


def velu3_map(P, a, b, x0, D, p):
    """Evaluate the degree-3 Velu isogeny and its y-coordinate.

    x'(P) = 2*(y^2 + D)/(x - x0)^2 - x - 4*x0, rational in x,
    y'(P) = y * dx'/dx (normalization c = 1 at infinity).
    """
    if P is None:
        return None
    x, y = P
    den = (x - x0) % p
    den2 = den * den % p
    num = (2 * ((x * x % p) * x + a * x + b + D)) % p
    inv_den2 = inv_mod(den2, p)
    x2 = (num * inv_den2 - x - 4 * x0) % p
    num_d = (2 * (3 * x * x + a)) % p
    den_d = (2 * den) % p
    deriv = ((num_d * den2 - num * den_d) % p) * inv_mod(den2 * den2 % p, p) % p
    deriv = (deriv - 1) % p
    y2 = (y * deriv) % p
    return (x2, y2)


# ---------- balanced BSGS benchmark ----------

def balanced_bsgs_count(P, Q, a, p, r):
    m = math.isqrt(r - 1) + 1
    table = {}
    ops = 0
    R = None
    for j in range(m):
        if R not in table:
            table[R] = j
        R = ec_add(R, P, a, p)
        ops += 1
    mP = R
    neg_mP = ec_neg(mP, p)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            k = i * m + table[cur]
            return k % r, ops, m
        cur = ec_add(cur, neg_mP, a, p)
        ops += 1
    return None, ops, m


def main():
    t_start = time.time()
    seed = 70701
    rng = random.Random(seed)
    need = 15
    curves = []

    # --- deterministic search for 18-bit prime-order curves with rational 3-isogeny ---
    while len(curves) < need:
        cand = rng.randrange(1 << 17, 1 << 18)
        p = nextprime(cand)
        if p >= (1 << 18) or p % 3 != 1:
            continue
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        t, Pscan = trace_bsgs(p, a, b, rng)
        if t is None:
            continue
        r = p + 1 - t
        if r <= (1 << 15) or not is_prime(r):
            continue
        if ec_mul(r, Pscan, a, p) is not None:
            continue
        # existence of F_p-rational 3-isogeny kernel: psi3 has a root in F_p
        if poly_root_count_evidence(p, psi3_poly(p, a, b)) < 1:
            continue
        curves.append((p, a, b, r))

    # deterministic generator P on each E: first x >= 0 giving a finite point
    def first_point(p, a, b):
        for x in range(p):
            v = (x * x % p * x + a * x + b) % p
            if v == 0:
                return (x, 0)
            y = sqrt_mod(v, p)
            if y is not None:
                return (x, y)
        return None

    order_matches = 0
    two_iso_blocked = 0
    dl_ok = 0
    transfers = 0
    all_order_matches = 0
    all_order_total = 0
    all_dl_ok = 0
    all_dl_total = 0
    total_ops_E = 0
    total_ops_E2 = 0
    per_curve = []
    gcd3_root_counts = []
    all_kernel_records = []

    for idx, (p, a, b, r) in enumerate(curves):
        # structural obstruction for l=2: psi2 = 4*(x^3+a*x+b) has no F_p root
        psi2 = [b % p, a % p, 0, 1]
        if poly_root_count_evidence(p, psi2) == 0:
            two_iso_blocked += 1
        roots = find_all_psi3_roots(p, a, b)
        gcd3_root_counts.append(len(roots))

        P = first_point(p, a, b)
        assert ec_mul(r, P, a, p) is None and P is not None
        rng_k = random.Random(seed + 1009 * (idx + 1))
        scalars = [rng_k.randrange(1, r) for _ in range(20)]

        curve_transfers = 0
        curve_ops_E = 0
        curve_ops_E2 = 0
        primary_order_match = False

        for root_idx, x0 in enumerate(roots):
            D, a2, b2 = velu3_coefficients(p, a, b, x0)
            # For odd prime-order curves, D must be a nonsquare (kernel not rational points)
            if pow(D, (p - 1) // 2, p) != p - 1:
                continue
            Qgen = velu3_map(P, a, b, x0, D, p)
            assert Qgen is not None
            # explicit curve-membership check on E'
            assert (Qgen[1] * Qgen[1] - (Qgen[0] ** 3 + a2 * Qgen[0] + b2)) % p == 0
            assert ec_mul(r, Qgen, a2, p) is None

            # Verify #E' = r independently via Hasse-interval BSGS on E'
            rng_check = random.Random(900000 + 31 * idx + root_idx)
            t2, _ = trace_bsgs(p, a2, b2, rng_check)
            this_order_match = bool(t2 is not None and p + 1 - t2 == r)
            all_order_total += 1
            if this_order_match:
                all_order_matches += 1
            if root_idx == 0 and this_order_match:
                primary_order_match = True

            this_transfers = 0
            for k in scalars:
                Q = ec_mul(k, P, a, p)
                # 1. discrete-log transport: phi(kP) == k*phi(P)
                lhs = velu3_map(Q, a, b, x0, D, p)
                rhs = ec_mul(k, Qgen, a2, p)
                all_dl_total += 1
                if lhs == rhs and lhs is not None:
                    all_dl_ok += 1
                    this_transfers += 1
                if root_idx == 0:
                    transfers += 1
                    if lhs == rhs and lhs is not None:
                        dl_ok += 1
                        curve_transfers += 1
                    # 2. balanced BSGS on E and E', same target scalar k
                    kE, opsE, mE = balanced_bsgs_count(P, Q, a, p, r)
                    kE2, opsE2, mE2 = balanced_bsgs_count(Qgen, lhs, a2, p, r)
                    assert kE == k and kE2 == k
                    total_ops_E += opsE
                    total_ops_E2 += opsE2
                    curve_ops_E += opsE
                    curve_ops_E2 += opsE2
            all_kernel_records.append({
                "curve": idx + 1, "root": x0, "p": p, "a_prime": a2,
                "b_prime": b2, "order_match": this_order_match,
                "dl_transfers": this_transfers
            })

        if primary_order_match:
            order_matches += 1
        per_curve.append({
            "index": idx + 1,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "psi3_roots": roots,
            "primary_order_match": primary_order_match,
            "primary_dl_transfers": curve_transfers,
            "bsgs_ops_E": curve_ops_E,
            "bsgs_ops_Eprime": curve_ops_E2,
        })

    ratio = total_ops_E2 / total_ops_E if total_ops_E else None
    complete_primary = (order_matches == 15 and dl_ok == 300)
    complete_all = (all_order_matches == all_order_total and
                    all_dl_ok == all_dl_total and all_order_total > 0)
    if complete_primary and complete_all and ratio is not None and 0.85 <= ratio <= 1.15:
        verdict = "supports"
    elif ratio is None or not (0.75 <= ratio <= 1.25) or not complete_primary or not complete_all:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    elapsed = time.time() - t_start
    result = {
        "ok": True,
        "task": "T-7420",
        "seed": seed,
        "curves": len(curves),
        "order_matches": order_matches,
        "order_total": len(curves),
        "dl_transfers": dl_ok,
        "dl_total": transfers,
        "all_rational_3_isogeny_kernels": all_order_total,
        "all_kernel_order_matches": all_order_matches,
        "all_kernel_dl_transfers": all_dl_ok,
        "all_kernel_dl_total": all_dl_total,
        "rational_2_isogeny_blocked": two_iso_blocked,
        "rational_3_kernel_root_counts": gcd3_root_counts,
        "all_kernel_records": all_kernel_records,
        "mean_ops_E": total_ops_E / transfers,
        "mean_ops_Eprime": total_ops_E2 / transfers,
        "pooled_bsgs_ratio": ratio,
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
        "elapsed_s": round(elapsed, 3),
        "per_curve": per_curve,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
