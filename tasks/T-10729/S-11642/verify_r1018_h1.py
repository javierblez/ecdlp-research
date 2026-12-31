#!/usr/bin/env python3
"""
verify_r1018_h1.py - Numeric verification of ECDLP.R1018.H1 on certified
prime-order j = 0 CM pseudo-Mersenne instances.

Family: E_b / F_p : y^2 = x^3 + b,  p = 2^k - c ≡ 1 (mod 3), a = 0, b in F_p^*,
prime order r > 3, cofactor h = 1, order-3 endomorphism phi(x, y) = (beta x, y)
with phi(P) = [lambda]P and lambda^2 + lambda + 1 ≡ 0 (mod r).

For each certified instance, with lambda a representative mod r and
q = (lambda^2 + lambda + 1) // r (so lambda^2 + lambda + 1 == q * r exactly),
this script checks the exact integer ring identities:

  H1a: lambda^3 - 1 == (lambda - 1) * q * r                (=> lambda^3 ≡ 1 mod r)
  H1b: (-lambda)^2 - (-lambda) + 1 == q * r                (Phi_6(-lambda) ≡ 0 mod r)
  H1c: (-lambda)^6 - 1 == (lambda - 1)(lambda^3 + 1) * q * r  (=> (-lambda)^6 ≡ 1 mod r)
  H1d: (a1 + b1 n) - s e (a2 + b2 n) == k r
       implies (b1 - s e b2) n - (s e a2 - a1) == k r
  fruitless: b1 ≡ s e b2 (mod r)  =>  the n-coefficient vanishes mod r
                                    (no information about n is recovered)

Pure Python standard library, deterministic, < 90 s.
Prints ECDLP_RESULT_JSON: {"ok": ...} on the final stdout line.
"""

import json
import math
import sys
import time


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


def mod_sqrt(n, p):
    """Tonelli-Shanks sqrt mod p (p odd prime), or None if non-residue."""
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) % p) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    kk = k
    while kk:
        if kk & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        kk >>= 1
    return R


def cube_root_of_unity(p):
    """Primitive cube root beta != 1 with beta^3 = 1 mod p (p = 1 mod 3)."""
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and pow(beta, 3, p) == 1:
            return beta
    raise ValueError("no cube root of unity")


def build_chi(p):
    exp = (p - 1) // 2
    chi = [0] * p
    for v in range(1, p):
        chi[v] = -1 if pow(v, exp, p) == p - 1 else 1
    return chi


def count_points(b, p, chi):
    s = 0
    for x in range(p):
        f = (x * x * x + b) % p
        s += chi[f]
    return p + 1 + s


def find_instance(k, c, b_start=1, max_b_scan=60):
    """Certified prime-order j = 0 instance for p = 2^k - c."""
    p = (1 << k) - c
    if p <= 3 or not is_prime(p):
        return None
    if p % 3 != 1:
        return None
    chi = build_chi(p)
    beta = cube_root_of_unity(p)
    b = b_start
    tried = 0
    while tried < max_b_scan:
        if b >= p:
            break
        if (4 * pow(b, 3, p)) % p == 0:
            b += 1
            tried += 1
            continue
        r = count_points(b, p, chi)
        if not (is_prime(r) and r > 3 and r % 3 == 1):
            b += 1
            tried += 1
            continue
        disc = (-3) % r
        sroot = mod_sqrt(disc, r)
        if sroot is None:
            b += 1
            tried += 1
            continue
        inv2 = pow(2, r - 2, r)
        lam = ((sroot - 1) * inv2) % r
        if (lam * lam + lam + 1) % r != 0:
            lam = ((-sroot - 1) * inv2) % r
        if (lam * lam + lam + 1) % r != 0:
            b += 1
            tried += 1
            continue
        # generator P of the prime-order group
        P = None
        for x in range(p):
            f = (x * x * x + b) % p
            if chi[f] != 1:
                continue
            y = mod_sqrt(f, p)
            for yy in (y, (-y) % p):
                cand = (x, yy % p)
                if ec_mul(r, cand, p) is None:
                    P = cand
                    break
            if P is not None:
                break
        if P is None:
            b += 1
            tried += 1
            continue
        phiP = ((beta * P[0]) % p, P[1] % p)
        lamP = ec_mul(lam, P, p)
        if phiP != lamP:
            b += 1
            tried += 1
            continue
        return {"k": k, "c": c, "p": p, "b": b, "r": r,
                "beta": beta, "lambda": lam, "P": P}
    return None


def check_cyclotomic(lam, r):
    """Verify H1a, H1b, H1c as exact integer identities."""
    q, rem = divmod(lam * lam + lam + 1, r)
    assert rem == 0, "lambda^2+lambda+1 not divisible by r"
    h1a = (lam ** 3 - 1) == (lam - 1) * q * r
    h1b = ((-lam) ** 2 - (-lam) + 1) == q * r
    h1c = ((-lam) ** 6 - 1) == (lam - 1) * (lam ** 3 + 1) * q * r
    return q, h1a, h1b, h1c


def check_collision_recovery(r, rng):
    """Verify H1d: collision recovery congruence, and the fruitless condition."""
    n = rng.randrange(1, r)
    s = rng.randrange(1, r)
    e = rng.randrange(1, r)
    b1 = rng.randrange(0, r)
    b2 = rng.randrange(0, r)
    a2 = rng.randrange(0, r)
    # choose a1 so the premise expression is 0 mod r:  expr = k * r
    a1 = (s * e * a2 - (b1 - s * e * b2) * n) % r
    expr = (a1 + b1 * n) - s * e * (a2 + b2 * n)
    assert expr % r == 0
    k = expr // r
    lhs = (b1 - s * e * b2) * n - (s * e * a2 - a1)
    h1d = (lhs == k * r)
    # fruitless self-collision: b1 ≡ s e b2 (mod r) kills the n-coefficient
    b1f = (s * e * b2) % r
    fruitless_coeff_vanish = ((b1f - s * e * b2) % r == 0)
    return h1d, fruitless_coeff_vanish, (expr, k)


def main():
    t0 = time.time()
    rng = __import__("random").Random(20261231)
    instances = []
    for k in (14, 16, 18, 20):
        for c in (3, 5, 9):
            p = (1 << k) - c
            if p % 3 != 1:
                continue
            inst = find_instance(k, c, b_start=1, max_b_scan=40)
            if inst is not None:
                instances.append(inst)
            if len(instances) >= 3:
                break
        if len(instances) >= 3:
            break

    inst_results = []
    all_ok = True
    for inst in instances:
        p = inst["p"]; r = inst["r"]; lam = inst["lambda"]
        q, h1a, h1b, h1c = check_cyclotomic(lam, r)
        h1d, fruitless, (expr, k) = check_collision_recovery(r, rng)
        ok = h1a and h1b and h1c and h1d and fruitless
        all_ok = all_ok and ok
        inst_results.append({
            "k": inst["k"], "c": inst["c"], "p": p, "b": inst["b"], "r": r,
            "lam": lam, "q": q,
            "lambda2_lam_plus1_eq_qr": (lam * lam + lam + 1) == q * r,
            "H1a_lam_cubed_minus_one": h1a,
            "H1b_phi6_neglam_eq_qr": h1b,
            "H1c_neglam_sixth_minus_one": h1c,
            "H1d_collision_recovery": h1d,
            "fruitless_coeff_vanishes": fruitless,
            "ok": ok,
        })

    elapsed = time.time() - t0
    summary = {
        "task": "T-10729",
        "contribution": "numeric verification of ECDLP.R1018.H1 cyclotomic eigenvalue and collision-recovery algebra on certified j=0 pseudo-Mersenne instances",
        "family": "E_b / F_p : y^2 = x^3 + b, p = 2^k - c ≡ 1 (mod 3), prime order r > 3, h = 1, phi(P) = [lambda]P",
        "identities": [
            "lambda^3 - 1 = (lambda - 1) * q * r",
            "Phi_6(-lambda) = (-lambda)^2 - (-lambda) + 1 = q * r",
            "(-lambda)^6 - 1 = (lambda - 1)(lambda^3 + 1) * q * r",
            "(a1 + b1 n) - s e (a2 + b2 n) = k r => (b1 - s e b2) n - (s e a2 - a1) = k r",
        ],
        "note": "fruitless self-collision: b1 ≡ s e b2 (mod r) makes the n-coefficient vanish mod r",
        "n_instances": len(instances),
        "instances": inst_results,
        "all_ok": all_ok,
        "elapsed_s": round(elapsed, 3),
        "ok": bool(len(instances) >= 2 and all_ok and elapsed < 90),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary))
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
