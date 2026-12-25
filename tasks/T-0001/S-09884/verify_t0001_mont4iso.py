#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-0001:
Universal Montgomery 4-Isogeny (Costello-Longa-Naehrig parametrization)
Phi_t = phi_{t^2} o phi_{alpha2} : M_{A(t), B} -> M_{2 - 4*t^4, t^6*alpha2^3*B}
with exact rational dual hat_Phi_t satisfying hat_Phi_t(Phi_t(P)) = [4]P and
Phi_t(hat_Phi_t(Q)) = [4]Q, plus lossless odd-prime-subgroup ECDLP transfer
across 6 certified prime-field Montgomery curves (300/300 BSGS transfers).

Emits flat timing-free scalar ECDLP_RESULT_JSON on stdout.
"""

import json
import math
import random
import sys
import time

SEED = 104004
PRIMES = (1009, 1277, 1601, 2029, 3001, 4099)
HOM_PAIRS = 100
ECDLP_TRIALS = 50


def is_prime(n: int) -> bool:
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


def legendre(a: int, p: int) -> int:
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def largest_prime_factor(n: int) -> int:
    best = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            best = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        best = max(best, n)
    return best


def mont_on_curve(P, A: int, B: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (B * y * y - (x * x * x + A * x * x + x)) % p == 0


def mont_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def mont_add(P, Q, A: int, B: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * B * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mont_mul(k: int, P, A: int, B: int, p: int):
    """Strictly unreduced binary scalar multiplication (never reduces k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = mont_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = mont_add(R, Q, A, B, p)
        Q = mont_add(Q, Q, A, B, p)
        k >>= 1
    return R


def phi2(P, alpha: int, p: int):
    if P is None:
        return None
    x, y = P
    d = (x - alpha) % p
    if d == 0:
        return None
    id1 = pow(d, -1, p)
    X = (x * (alpha * x - 1) * id1) % p
    Y = (y * (x * x - 2 * alpha * x + 1) * id1 * id1) % p
    return (X, Y)


def hat_phi2(P, alpha: int, p: int):
    if P is None:
        return None
    X, Y = P
    if X == 0:
        return None
    Xnew = (pow(X + 1, 2, p) * pow((4 * alpha * X) % p, -1, p)) % p
    Ynew = (Y * (X * X - 1) * pow((8 * X * X) % p, -1, p)) % p
    return (Xnew, Ynew)


def direct_phi4_x(x: int, t: int, alpha2: int, p: int):
    den = ((x - alpha2) * pow(x - t, 2, p)) % p
    if den == 0:
        return None
    num = (x * (alpha2 * x - 1) * pow(t * x - 1, 2, p)) % p
    return (num * pow(den, -1, p)) % p


def enumerate_mont_points(A: int, B: int, p: int):
    invB = pow(B, -1, p)
    pts = [None]
    for x in range(p):
        rhs = ((pow(x, 3, p) + A * x * x + x) * invB) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            pts.append((x, y))
            pts.append((x, (-y) % p))
    return pts


def bsgs_mont(G, Q, r: int, A: int, B: int, p: int) -> int:
    M = math.isqrt(r) + 1
    table = {None: 0}
    cur = G
    for j in range(1, M):
        table[cur] = j
        cur = mont_add(cur, G, A, B, p)
    step = mont_neg(mont_mul(M, G, A, B, p), p)
    gamma = Q
    for i in range(M + 1):
        if gamma in table:
            return (i * M + table[gamma]) % r
        gamma = mont_add(gamma, step, A, B, p)
    raise RuntimeError("BSGS failed")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    out = {
        "task_id": "T-0001",
        "reduction": "universal_montgomery_4_isogeny",
        "seed": SEED,
        "curves_tested": len(PRIMES),
    }

    total_pts_checked = 0
    total_dual_fwd_ok = 0
    total_dual_rev_ok = 0
    total_hom_ok = 0
    total_ecdlp_ok = 0
    codomain_split_count = 0
    codomain_nonsplit_count = 0

    for idx, p in enumerate(PRIMES):
        assert is_prime(p)
        # Find smallest t >= 2 with t^2 != 1, t^2 != -1, t^4 != 1, and y4 rational for B=1,
        # and odd prime subgroup factor r >= 29 (forcing alternating split/nonsplit when possible)
        want_split = (idx % 2 == 0)
        chosen = None
        for prefer_split in (True, False):
            for t in range(2, p - 1):
                if (t * t - 1) % p == 0 or (t * t + 1) % p == 0:
                    continue
                if prefer_split and ((legendre(pow(t, 4, p) - 1, p) == 1) != want_split):
                    continue
                alpha2 = ((t * t + 1) * pow(2 * t, -1, p)) % p
                A0 = (-(alpha2 + pow(alpha2, -1, p))) % p
                rhs4 = (pow(t, 3, p) + A0 * t * t + t) % p
                if rhs4 == 0 or legendre(rhs4, p) != 1:
                    continue
                pts0 = enumerate_mont_points(A0, 1, p)
                n0 = len(pts0)
                r = largest_prime_factor(n0)
                if r >= 29 and r % 2 == 1 and n0 % (r * r) != 0:
                    chosen = (t, alpha2, A0, pts0, n0, r)
                    break
            if chosen is not None:
                break
        assert chosen is not None
        t, alpha2, A0, pts0, n0, r = chosen

        B0 = 1
        t2 = (t * t) % p
        A1 = (2 - 4 * alpha2 * alpha2) % p
        B1 = pow(alpha2, 3, p)
        A2 = (2 - 4 * pow(t, 4, p)) % p
        B2 = (B1 * pow(t, 6, p)) % p

        # Verify Lean coefficient chain & discriminant factorizations
        assert A0 == (-(pow(t, 4, p) + 6 * t * t + 1) * pow((2 * t * (t * t + 1)) % p, -1, p)) % p
        assert A1 == (-(pow(t, 4, p) + 1) * pow(t2, -1, p)) % p
        assert (A0 * A0 - 4) % p == pow(((t * t - 1) ** 2 * pow((2 * t * (t * t + 1)) % p, -1, p)) % p, 2, p)
        assert (A1 * A1 - 4) % p == pow(((pow(t, 4, p) - 1) * pow(t2, -1, p)) % p, 2, p)
        assert (A2 * A2 - 4) % p == (16 * pow(t, 4, p) * (pow(t, 4, p) - 1)) % p

        # Check exact Tate isogeny order equality across all three curves
        pts1 = enumerate_mont_points(A1, B1, p)
        pts2 = enumerate_mont_points(A2, B2, p)
        if len(pts1) != n0 or len(pts2) != n0:
            violations += 1

        # Verify codomain 2-torsion splitting criterion
        t4m1_sq = (legendre(pow(t, 4, p) - 1, p) == 1)
        codomain_2tor = sum(1 for pt in pts2 if pt is None or pt[1] == 0)
        if (codomain_2tor == 4) != t4m1_sq:
            violations += 1
        if t4m1_sq:
            codomain_split_count += 1
        else:
            codomain_nonsplit_count += 1

        # Check exact kernel = {O, (t, +-y4), (alpha2, 0)}
        y4 = sqrt_mod((pow(t, 3, p) + A0 * t * t + t) % p, p)
        P4 = (t, y4)
        assert mont_mul(2, P4, A0, B0, p) == (alpha2, 0)
        assert mont_mul(4, P4, A0, B0, p) is None
        expected_ker = {None, P4, mont_neg(P4, p), (alpha2, 0)}

        def Phi4(P):
            return phi2(phi2(P, alpha2, p), t2, p)

        def HatPhi4(Q):
            return hat_phi2(hat_phi2(Q, t2, p), alpha2, p)

        actual_ker = set()
        for P in pts0:
            total_pts_checked += 1
            Q1 = phi2(P, alpha2, p)
            Q2 = phi2(Q1, t2, p)
            if not mont_on_curve(Q1, A1, B1, p) or not mont_on_curve(Q2, A2, B2, p):
                violations += 1
            if Q2 is None:
                actual_ker.add(P)
            else:
                if P is not None:
                    dx = direct_phi4_x(P[0], t, alpha2, p)
                    if dx != Q2[0]:
                        violations += 1
            # Dual composition hat_Phi4(Phi4(P)) == [4]P
            if HatPhi4(Q2) == mont_mul(4, P, A0, B0, p):
                total_dual_fwd_ok += 1
            else:
                violations += 1
        if actual_ker != expected_ker:
            violations += 1

        # Homomorphism check (100 random pairs) & reverse dual Phi4(HatPhi4(Q)) == [4]Q (100 points)
        for _ in range(HOM_PAIRS):
            P = pts0[rng.randrange(n0)]
            Q = pts0[rng.randrange(n0)]
            if Phi4(mont_add(P, Q, A0, B0, p)) == mont_add(Phi4(P), Phi4(Q), A2, B2, p):
                total_hom_ok += 1
            else:
                violations += 1
            R2 = pts2[rng.randrange(n0)]
            if Phi4(HatPhi4(R2)) == mont_mul(4, R2, A2, B2, p):
                total_dual_rev_ok += 1
            else:
                violations += 1

        # Certify prime-order-r subgroup generator G with unreduced [r]G = O, [r-1]G = -G
        cof = n0 // r
        assert math.gcd(4, r) == 1
        G = None
        for P in pts0:
            if P is None:
                continue
            cand = mont_mul(cof, P, A0, B0, p)
            if cand is not None:
                G = cand
                break
        assert G is not None
        assert mont_mul(r, G, A0, B0, p) is None
        assert mont_mul(r - 1, G, A0, B0, p) == mont_neg(G, p)
        G2 = Phi4(G)
        assert G2 is not None and mont_mul(r, G2, A2, B2, p) is None

        # 50 seeded BSGS ECDLP transfers through Phi4
        c_ecdlp_ok = 0
        for _ in range(ECDLP_TRIALS):
            k_true = rng.randrange(1, r)
            Q = mont_mul(k_true, G, A0, B0, p)
            Q2 = Phi4(Q)
            k_rec = bsgs_mont(G2, Q2, r, A2, B2, p)
            if k_rec == k_true and mont_mul(k_rec, G, A0, B0, p) == Q:
                c_ecdlp_ok += 1
                total_ecdlp_ok += 1
            else:
                violations += 1

        tag = f"p{p}"
        out[f"{tag}_t"] = t
        out[f"{tag}_A0"] = A0
        out[f"{tag}_A2"] = A2
        out[f"{tag}_order"] = n0
        out[f"{tag}_prime_r"] = r
        out[f"{tag}_codomain_2tor"] = codomain_2tor
        out[f"{tag}_ecdlp_pass"] = c_ecdlp_ok

    out["total_pts_checked"] = total_pts_checked
    out["total_dual_fwd_ok"] = total_dual_fwd_ok
    out["total_dual_rev_ok"] = total_dual_rev_ok
    out["total_hom_ok"] = total_hom_ok
    out["total_ecdlp_ok"] = total_ecdlp_ok
    out["codomain_split_count"] = codomain_split_count
    out["codomain_nonsplit_count"] = codomain_nonsplit_count
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_dual_fwd_ok == total_pts_checked
        and total_dual_rev_ok == len(PRIMES) * HOM_PAIRS
        and total_hom_ok == len(PRIMES) * HOM_PAIRS
        and total_ecdlp_ok == len(PRIMES) * ECDLP_TRIALS == 300
    )

    elapsed_s = time.perf_counter() - t0
    sys.stderr.write(f"verify_t0001_mont4iso elapsed: {elapsed_s:.3f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
