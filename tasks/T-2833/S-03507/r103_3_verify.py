#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R103.3 (GLV Shamir doubling-reduction benchmark on 10 j=0 curves)."""
import json
import math
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul_bin(k, P, p):
    if k < 0:
        k, P = -k, ec_neg(P, p)
    R = None
    dbls = 0
    for bit in bin(k)[2:]:
        R = ec_add(R, R, p)
        dbls += 1
        if bit == "1":
            R = ec_add(R, P, p)
    return R, dbls


def glv_short_basis(r, lam):
    r0, t0 = r, 0
    r1, t1 = lam % r, 1
    bound = math.isqrt(r)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    v1 = (r1, -t1)
    q = r0 // r1
    r2, t2 = r0 - q * r1, t0 - q * t1
    v2 = (r0, -t0) if r0 * r0 + t0 * t0 <= r2 * r2 + t2 * t2 else (r2, -t2)
    return v1, v2


def shamir_mul(k1, P1, k2, P2, p):
    if k1 < 0:
        k1, P1 = -k1, ec_neg(P1, p)
    if k2 < 0:
        k2, P2 = -k2, ec_neg(P2, p)
    P12 = ec_add(P1, P2, p)
    L = max(k1.bit_length(), k2.bit_length())
    R = None
    dbls = 0
    for i in range(L - 1, -1, -1):
        R = ec_add(R, R, p)
        dbls += 1
        b1 = (k1 >> i) & 1
        b2 = (k2 >> i) & 1
        if b1 and b2:
            R = ec_add(R, P12, p)
        elif b1:
            R = ec_add(R, P1, p)
        elif b2:
            R = ec_add(R, P2, p)
    return R, dbls


def main():
    rng = random.Random(1033)
    curves = []
    p = 1009
    while len(curves) < 10:
        if p % 6 == 1 and is_prime(p):
            # find cube root of unity beta in F_p
            beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
            for b in range(2, 30):
                cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
                if is_prime(cnt) and cnt != p and cnt % 3 == 1:
                    # find generator G
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                            G = (x, y)
                            phiG = ((beta * x) % p, y)
                            # find lam such that phiG == lam * G
                            for g in range(2, 50):
                                cand_l = pow(g, (cnt - 1) // 3, cnt)
                                if cand_l != 1 and (cand_l * cand_l + cand_l + 1) % cnt == 0:
                                    if ec_mul_bin(cand_l, G, p)[0] == phiG:
                                        curves.append((p, b, cnt, beta, cand_l, G, phiG))
                                        break
                                    cand_l2 = (cnt - 1 - cand_l) % cnt
                                    if ec_mul_bin(cand_l2, G, p)[0] == phiG:
                                        curves.append((p, b, cnt, beta, cand_l2, G, phiG))
                                        break
                            break
                    if len(curves) and curves[-1][0] == p:
                        break
        p += 6

    total = 0
    bin_dbls = 0
    glv_dbls = 0
    for p, b, r, beta, lam, G, phiG in curves:
        v1, v2 = glv_short_basis(r, lam)
        det = v1[0] * v2[1] - v1[1] * v2[0]
        for _ in range(20):
            k = rng.randrange(r // 2, r)
            b1 = round(k * v2[1] / det)
            b2 = round(-k * v1[1] / det)
            k1 = k - b1 * v1[0] - b2 * v2[0]
            k2 = -b1 * v1[1] - b2 * v2[1]
            P_bin, db = ec_mul_bin(k, G, p)
            P_glv, dg = shamir_mul(k1, G, k2, phiG, p)
            assert P_bin == P_glv
            bin_dbls += db
            glv_dbls += dg
            total += 1

    print(json.dumps({
        "step": "R103.3",
        "curves_tested": len(curves),
        "total_scalar_muls": total,
        "mean_binary_doublings": round(bin_dbls / total, 2),
        "mean_glv_shamir_doublings": round(glv_dbls / total, 2),
        "doubling_reduction_factor": round(bin_dbls / glv_dbls, 2),
        "all_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()
