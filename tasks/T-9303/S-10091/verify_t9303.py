#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9303 (ECDLP.R1064.IsogenyBarrier):
Certifies concrete degree-2 and degree-3 Velu isogenies on prime-order subgroups
over F_10007, confirming exact prime order preservation addOrderOf(phi(P)) = r,
injectivity on <P>, and lossless dlog transfer Q = [n]P <-> phi(Q) = [n]phi(P).
"""

import json
import random
import sys
import time

SEED = 9303
P_MOD = 10007


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_add(P1, P2, a: int, p: int = P_MOD):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, Pt, a: int, p: int = P_MOD):
    """Unreduced binary double-and-add scalar multiplication."""
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(Pt, a: int, b: int, p: int = P_MOD) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def exact_curve_order(a: int, b: int, p: int = P_MOD) -> int:
    total = 1 + p
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        total += 1 if pow(rhs, exp, p) == 1 else -1
    return total


def largest_prime_factor(n: int) -> int:
    d = 2
    best = 1
    while d * d <= n:
        while n % d == 0:
            best = d
            n //= d
        d += 1 if d == 2 else 2
    return max(best, n)


def find_prime_order_generator(a: int, b: int, N: int, r: int, p: int = P_MOD):
    cof = N // r
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p == rhs:
                G = ec_mul(cof, (x, y), a, p)
                if G is not None and ec_mul(r, G, a, p) is None:
                    return G
    raise RuntimeError("No prime-order generator found")


def velu_2_isogeny(a: int, b: int, Kpt, p: int = P_MOD):
    x0, y0 = Kpt
    assert y0 == 0 and on_curve(Kpt, a, b, p)
    gx = (3 * x0 * x0 + a) % p
    v = gx
    w = (x0 * gx) % p
    a2 = (a - 5 * v) % p
    b2 = (b - 7 * w) % p

    def phi(Q):
        if Q is None:
            return None
        x, y = Q
        dx = (x - x0) % p
        if dx == 0:
            return None
        inv1 = pow(dx, -1, p)
        inv2 = (inv1 * inv1) % p
        return ((x + v * inv1) % p, (y * (1 - v * inv2)) % p)

    return a2, b2, phi


def velu_3_isogeny(a: int, b: int, Kpt, p: int = P_MOD):
    x0, y0 = Kpt
    assert y0 != 0 and on_curve(Kpt, a, b, p) and ec_mul(3, Kpt, a, p) is None
    gx = (3 * x0 * x0 + a) % p
    gy = (2 * y0) % p
    v = (2 * gx) % p
    u = (gy * gy) % p
    w = (u + x0 * v) % p
    a2 = (a - 5 * v) % p
    b2 = (b - 7 * w) % p

    def phi(Q):
        if Q is None:
            return None
        x, y = Q
        dx = (x - x0) % p
        if dx == 0:
            return None
        inv1 = pow(dx, -1, p)
        inv2 = (inv1 * inv1) % p
        inv3 = (inv2 * inv1) % p
        return ((x + v * inv1 + u * inv2) % p, (y * (1 - v * inv2 - 2 * u * inv3)) % p)

    return a2, b2, phi


def audit_transfer(a: int, b: int, a2: int, b2: int, phi, G, r: int, rng: random.Random):
    violations = 0
    fG = phi(G)
    # Prime order preservation: f(G) != O and [r]f(G) = O
    if fG is None or not on_curve(fG, a2, b2) or ec_mul(r, fG, a2) is not None:
        violations += 1
    # Test 50 deterministic scalars n in [0, r-1]: Q=[n]G <-> phi(Q)=[n]phi(G)
    # plus 50 mismatching (m != n) negative checks confirming injectivity on <G>
    pos_passed = 0
    neg_passed = 0
    for _ in range(50):
        n = rng.randrange(r)
        m = (n + rng.randrange(1, r)) % r
        Q = ec_mul(n, G, a)
        fQ = phi(Q)
        if fQ == ec_mul(n, fG, a2):
            pos_passed += 1
        else:
            violations += 1
        if fQ != ec_mul(m, fG, a2):
            neg_passed += 1
        else:
            violations += 1
    return pos_passed, neg_passed, violations


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # Instance 1: 2-isogeny on E1: y^2 = x^3 + x / F_10007 (kernel <(0, 0)>)
    a1, b1 = 1, 0
    N1 = exact_curve_order(a1, b1)
    r1 = largest_prime_factor(N1)
    assert is_prime(r1) and r1 > 2
    G1 = find_prime_order_generator(a1, b1, N1, r1)
    a1p, b1p, phi2 = velu_2_isogeny(a1, b1, (0, 0))
    pos2, neg2, v2 = audit_transfer(a1, b1, a1p, b1p, phi2, G1, r1, rng)
    violations += v2

    # Instance 2: 3-isogeny on E2: y^2 = x^3 + 1 / F_10007 (kernel <(0, 1)>)
    a2, b2 = 0, 1
    N2 = exact_curve_order(a2, b2)
    r2 = largest_prime_factor(N2)
    assert is_prime(r2) and r2 > 3
    G2 = find_prime_order_generator(a2, b2, N2, r2)
    a2p, b2p, phi3 = velu_3_isogeny(a2, b2, (0, 1))
    pos3, neg3, v3 = audit_transfer(a2, b2, a2p, b2p, phi3, G2, r2, rng)
    violations += v3

    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t9303] iso2: N={N1} r={r1} ({pos2}/50 pos, {neg2}/50 neg) | "
        f"iso3: N={N2} r={r2} ({pos3}/50 pos, {neg3}/50 neg) | elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9303",
        "seed": SEED,
        "p": P_MOD,
        "iso2_group_order": N1,
        "iso2_prime_r": r1,
        "iso2_transfer_pos_passed": pos2,
        "iso2_transfer_neg_passed": neg2,
        "iso3_group_order": N2,
        "iso3_prime_r": r2,
        "iso3_transfer_pos_passed": pos3,
        "iso3_transfer_neg_passed": neg3,
        "violations": violations,
        "ok": violations == 0 and pos2 == 50 and neg2 == 50 and pos3 == 50 and neg3 == 50,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
