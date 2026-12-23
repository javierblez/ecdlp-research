#!/usr/bin/env python3
"""
T-7505 Companion Verifier: J0-GLV-Babai.1
Numerically cross-checks all Lean 4 theorems in ECDLP.R361J0 (glv_mod_congruence,
glv_babai_k1_bound, glv_babai_k2_bound, glv_babai_l2_bound, and
eisenstein_norm_ineq a^2 + b^2 <= 2*(a^2 - a*b + b^2)) across secp256k1 and
20 deterministic prime-order j=0 CM curves (2,100 scalar decompositions total).
"""

import hashlib
import json
import math
import time

SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def sqrt_mod(a: int, p: int):
    a %= p
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def round_div(n: int, r: int) -> int:
    """Exact match to Lean roundDiv (n r : Int) := (2 * n + r) // (2 * r)."""
    return (2 * n + r) // (2 * r)


def eisenstein_glv_basis(r: int, lam: int):
    """
    Find short Eisenstein generator (a, b) with a + lam*b == 0 (mod r) and
    a^2 - a*b + b^2 == r via half-GCD, then set v1 = (a, -b)? Wait:
    if a + lam*b == 0 (mod r), then multiplying by (lam + 1) = -lam^2 (or -lam):
    let's check (-b) + lam*(b - a) == -(b + lam*(a - b)):
    Wait: lam^2 + lam + 1 == 0 (mod r). If a + lam*b == 0 (mod r), multiply by lam:
    a*lam + b*lam^2 == a*lam + b*(-lam - 1) == -b + lam*(a - b) == 0 (mod r)!
    And det((a, b), (-b, a - b)) = a*(a - b) - b*(-b) = a^2 - a*b + b^2 = r!
    """
    r0, r1 = r, lam % r
    t0, t1 = 0, 1
    limit = math.isqrt(r)
    while r1 > limit:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    a, b = r1, -t1
    assert (a + lam * b) % r == 0
    assert a * a - a * b + b * b == r
    v1 = (a, b)
    v2 = (-b, a - b)
    assert v1[0] * v2[1] - v1[1] * v2[0] == r
    assert (v2[0] + lam * v2[1]) % r == 0
    return v1, v2


def main():
    t0 = time.time()
    instances = [("secp256k1", SECP_R, SECP_LAM)]

    p_cand = 1 << 24
    while len(instances) < 21:
        p_cand += 1
        if p_cand % 3 != 1 or not is_prime(p_cand):
            continue
        r0 = sqrt_mod(p_cand - 3, p_cand)
        if (r0 & 1) == 0:
            r0 = p_cand - r0
        x0, x1 = 2 * p_cand, r0
        lim = math.isqrt(4 * p_cand)
        while x1 > lim:
            x0, x1 = x1, x0 % x1
        rem = 4 * p_cand - x1 * x1
        if rem % 3 != 0:
            continue
        v = math.isqrt(rem // 3)
        if 3 * v * v != rem:
            continue
        r = p_cand + 1 - x1
        if r > 3 and is_prime(r):
            s3 = sqrt_mod(r - 3, r)
            lam = ((s3 - 1) * ((r + 1) // 2)) % r
            instances.append((f"j0_p{p_cand}", r, lam))

    cong_ok = 0
    k1_ok = 0
    k2_ok = 0
    l2_ok = 0
    eis_ok = 0

    for name, r, lam in instances:
        (a1, b1), (a2, b2) = eisenstein_glv_basis(r, lam)
        if a1 * a1 + b1 * b1 <= 2 * (a1 * a1 - a1 * b1 + b1 * b1) == 2 * r:
            eis_ok += 1
        for i in range(100):
            h = hashlib.sha256(f"T7505-{name}-{i}".encode()).digest()
            k = (int.from_bytes(h, "big") % (r - 1)) + 1
            c1 = round_div(b2 * k, r)
            c2 = round_div(-b1 * k, r)
            k1 = k - c1 * a1 - c2 * a2
            k2 = -c1 * b1 - c2 * b2
            if (k1 + lam * k2 - k) % r == 0:
                cong_ok += 1
            if 2 * abs(k1) <= abs(a1) + abs(a2):
                k1_ok += 1
            if 2 * abs(k2) <= abs(b1) + abs(b2):
                k2_ok += 1
            if 2 * (k1 * k1 + k2 * k2) <= a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2:
                l2_ok += 1

    assert eis_ok == 21
    assert cong_ok == 2100 and k1_ok == 2100 and k2_ok == 2100 and l2_ok == 2100
    dt = round(time.time() - t0, 3)
    out = {
        "ok": True,
        "curves_checked": 21,
        "eisenstein_norm_le_2r_verified": 21,
        "glv_congruence_verified": 2100,
        "glv_linf_bounds_verified": 2100,
        "glv_l2_bound_verified": 2100,
    }
    print(f"T-7505 companion verifier completed in {dt}s")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
