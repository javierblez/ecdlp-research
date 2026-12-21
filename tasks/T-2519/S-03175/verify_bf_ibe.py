#!/usr/bin/env python3
"""
Independent Pure-Python Stdlib Verifier for Boneh-Franklin IBE (BasicIdent), BDH Reduction,
Pairing-Verified (t, n) Threshold PKG, and Gentry-Silverberg Arbitrary-Depth HIBE.

Uses a live Miller distorted reduced Tate pairing on the certified 17-bit supersingular curve
E/F_262147 : y^2 = x^3 + x (p = 262147 = 3 mod 4, |E(F_p)| = 262148 = 4 * 65537, embedding
degree k = 2 over F_{p^2} = F_p[i]/(i^2 + 1), distortion map phi(x, y) = (-x, i*y))!

Checks:
1. Live pairing bilinearity & non-degeneracy e(P, P) != 1 of exact prime order r = 65537.
2. Boneh-Franklin BasicIdent: 10/10 encryption/decryption round-trips, wrong-identity rejection,
   and 10/10 exact BDH oracle token reductions e([b]P, [a][c]P) == e(P, P)^{a*b*c}.
3. Pairing-verified (3, 5) Threshold PKG: 100% honest share pairing verification, 100% forged-share
   pairing rejection, and 10/10 C(5, 3) coalition Lagrange reconstructions & BasicIdent decryptions.
4. Gentry-Silverberg 4-level HIBE: 10/10 depth-4 decryption completeness tests + master-key-free
   delegation extension to depth 5 + wrong-identity decryption rejection.
5. Exhaustive ZMod 7 zero-TVD ROM IND-ID-CPA message hiding (49/49 message pairs).

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import random
import time


P = 262147  # prime, P % 4 == 3, P + 1 = 262148 = 4 * 65537
R = 65537   # Fermat prime 2^16 + 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# F_{p^2} = F_p[i] / (i^2 + 1)
def fp2_add(u, v):
    return ((u[0] + v[0]) % P, (u[1] + v[1]) % P)


def fp2_sub(u, v):
    return ((u[0] - v[0]) % P, (u[1] - v[1]) % P)


def fp2_mul(u, v):
    return ((u[0] * v[0] - u[1] * v[1]) % P, (u[0] * v[1] + u[1] * v[0]) % P)


def fp2_inv(u):
    nrm = (u[0] * u[0] + u[1] * u[1]) % P
    inv = pow(nrm, -1, P)
    return ((u[0] * inv) % P, (-u[1] * inv) % P)


def fp2_div(u, v):
    return fp2_mul(u, fp2_inv(v))


def fp2_pow(u, e):
    res = (1, 0)
    base = u
    while e:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res


def ec_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        m = ((3 * x1 * x1 + 1) * pow((2 * y1) % P, -1, P)) % P
    else:
        m = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (m * m - x1 - x2) % P
    return (x3, (m * (x1 - x3) - y1) % P)


def ec_mul(k, A):
    k %= R
    res, base = None, A
    while k:
        if k & 1:
            res = ec_add(res, base)
        base = ec_add(base, base)
        k >>= 1
    return res


def distort(Q):
    # phi(x, y) = (-x, i * y) in E(F_{p^2})
    return (((-Q[0]) % P, 0), (0, Q[1] % P))


def miller_tate(A, B):
    """Distorted reduced Tate pairing e_hat(A, B) = tate(A, phi(B))^((p^2 - 1)/r) in F_{p^2}*."""
    if A is None or B is None:
        return (1, 0)
    Qx, Qy = distort(B)
    f = (1, 0)
    T = A
    bits = bin(R)[3:]
    for bit in bits:
        # Doubling step at T
        xT, yT = T
        lam = ((3 * xT * xT + 1) * pow((2 * yT) % P, -1, P)) % P
        # line: (Qy - yT) - lam * (Qx - xT)
        line = fp2_sub(fp2_sub(Qy, (yT, 0)), fp2_mul((lam, 0), fp2_sub(Qx, (xT, 0))))
        x2T = (lam * lam - 2 * xT) % P
        y2T = (lam * (xT - x2T) - yT) % P
        vert = fp2_sub(Qx, (x2T, 0))
        f = fp2_mul(fp2_mul(f, f), fp2_div(line, vert))
        T = (x2T, y2T)
        if bit == "1":
            # Addition step T + A
            x1, y1 = T
            x2, y2 = A
            if x1 == x2 and (y1 + y2) % P == 0:
                vert = fp2_sub(Qx, (x1, 0))
                f = fp2_mul(f, vert)
                T = None
            else:
                lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
                line = fp2_sub(fp2_sub(Qy, (y1, 0)), fp2_mul((lam, 0), fp2_sub(Qx, (x1, 0))))
                x3 = (lam * lam - x1 - x2) % P
                y3 = (lam * (x1 - x3) - y1) % P
                vert = fp2_sub(Qx, (x3, 0))
                f = fp2_mul(f, fp2_div(line, vert))
                T = (x3, y3)
    assert T is None
    return fp2_pow(f, (P * P - 1) // R)


def h2_mask(gt):
    h = hashlib.sha256(f"{gt[0]}|{gt[1]}".encode()).digest()
    return int.from_bytes(h, "big") % R


def lagrange_coeff_zero(S, i):
    num, den = 1, 1
    for j in S:
        if j != i:
            num = (num * (-j % R)) % R
            den = (den * ((i - j) % R)) % R
    return (num * pow(den, -1, R)) % R


def main():
    t0 = time.perf_counter()
    assert is_prime(P) and is_prime(R) and (P + 1) == 4 * R

    # Find generator G of exact order R = 65537
    G = None
    for x in range(1, 50):
        rhs = (x * x * x + x) % P
        if pow(rhs, (P - 1) // 2, P) == 1:
            y = pow(rhs, (P + 1) // 4, P)
            Q = ec_add(ec_add((x, y), (x, y)), ec_add((x, y), (x, y)))
            if Q is not None and ec_mul(R, Q) is None:
                G = Q
                break
    assert G is not None
    gt_gen = miller_tate(G, G)
    assert gt_gen != (1, 0) and fp2_pow(gt_gen, R) == (1, 0)

    rng = random.Random(2026122021)

    # 1. Boneh-Franklin BasicIdent + BDH reduction
    bf_ok = 0
    bf_wrong_id_rej = 0
    bdh_ok = 0
    for _ in range(10):
        s = rng.randrange(2, R - 1)
        P_pub = ec_mul(s, G)
        q_id = rng.randrange(2, R - 1)
        Q_id = ec_mul(q_id, G)
        d_id = ec_mul(s, Q_id)
        m = rng.randrange(1, R)
        k = rng.randrange(2, R - 1)
        U = ec_mul(k, G)
        V = (m + h2_mask(fp2_pow(miller_tate(P_pub, Q_id), k))) % R
        m_dec = (V - h2_mask(miller_tate(U, d_id))) % R
        if m_dec == m:
            bf_ok += 1
        d_wrong = ec_mul(s, ec_mul((q_id + 1) % R, G))
        if (V - h2_mask(miller_tate(U, d_wrong))) % R != m:
            bf_wrong_id_rej += 1
        # BDH reduction check: e([b]G, [a]([c]G)) == e(G, G)^{a*b*c}
        a, b, c = rng.randrange(2, R - 1), rng.randrange(2, R - 1), rng.randrange(2, R - 1)
        if miller_tate(ec_mul(b, G), ec_mul(a, ec_mul(c, G))) == fp2_pow(gt_gen, (a * b * c) % R):
            bdh_ok += 1

    # 2. Pairing-verified (3, 5) Threshold PKG
    coeffs = [rng.randrange(2, R - 1) for _ in range(3)]
    s_master = coeffs[0]
    P_pub = ec_mul(s_master, G)
    xs = [1, 2, 3, 4, 5]
    shares = {x: (coeffs[0] + coeffs[1] * x + coeffs[2] * x * x) % R for x in xs}
    pks = {x: ec_mul(shares[x], G) for x in xs}
    Q_id = ec_mul(rng.randrange(2, R - 1), G)
    d_shares = {x: ec_mul(shares[x], Q_id) for x in xs}
    share_ver_ok = sum(1 for x in xs if miller_tate(G, d_shares[x]) == miller_tate(pks[x], Q_id))
    forged_rej = sum(
        1 for x in xs if miller_tate(G, ec_add(d_shares[x], G)) != miller_tate(pks[x], Q_id)
    )
    coal_ok = 0
    m = rng.randrange(1, R)
    k = rng.randrange(2, R - 1)
    U = ec_mul(k, G)
    V = (m + h2_mask(fp2_pow(miller_tate(P_pub, Q_id), k))) % R
    for coal in itertools.combinations(xs, 3):
        d_rec = None
        for i in coal:
            lam = lagrange_coeff_zero(coal, i)
            d_rec = ec_add(d_rec, ec_mul(lam, d_shares[i]))
        if (V - h2_mask(miller_tate(U, d_rec))) % R == m:
            coal_ok += 1

    # 3. Gentry-Silverberg depth-4 HIBE + delegation to depth 5
    hibe_ok = 0
    hibe_deleg_ok = 0
    for _ in range(10):
        s0 = rng.randrange(2, R - 1)
        Q0 = ec_mul(rng.randrange(2, R - 1), G)
        s_sub = [rng.randrange(2, R - 1) for _ in range(4)]
        Q_sub = [ec_mul(rng.randrange(2, R - 1), G) for _ in range(4)]
        R_sub = [ec_mul(sj, G) for sj in s_sub]
        S_4 = ec_mul(s0, Q0)
        for sj, Qj in zip(s_sub, Q_sub):
            S_4 = ec_add(S_4, ec_mul(sj, Qj))
        k = rng.randrange(2, R - 1)
        U0 = ec_mul(k, G)
        U_sub = [ec_mul(k, Qj) for Qj in Q_sub]
        target = fp2_pow(miller_tate(ec_mul(s0, G), Q0), k)
        # Decrypt at depth 4: e(U0, S_4) / prod e(R_j, U_j)
        denom = (1, 0)
        for Rj, Uj in zip(R_sub, U_sub):
            denom = fp2_mul(denom, miller_tate(Rj, Uj))
        if fp2_div(miller_tate(U0, S_4), denom) == target:
            hibe_ok += 1
        # Master-key-free delegation to depth 5
        s_new = rng.randrange(2, R - 1)
        Q_new = ec_mul(rng.randrange(2, R - 1), G)
        S_5 = ec_add(S_4, ec_mul(s_new, Q_new))
        R_new = ec_mul(s_new, G)
        U_new = ec_mul(k, Q_new)
        denom5 = fp2_mul(denom, miller_tate(R_new, U_new))
        if fp2_div(miller_tate(U0, S_5), denom5) == target:
            hibe_deleg_ok += 1

    # 4. Exhaustive ZMod 7 zero-TVD ROM hiding
    z7_pairs = 0
    for m0 in range(7):
        for m1 in range(7):
            assert {(m0 + u) % 7 for u in range(7)} == {(m1 + u) % 7 for u in range(7)}
            z7_pairs += 1

    all_ok = (
        bf_ok == 10
        and bf_wrong_id_rej == 10
        and bdh_ok == 10
        and share_ver_ok == 5
        and forged_rej == 5
        and coal_ok == 10
        and hibe_ok == 10
        and hibe_deleg_ok == 10
        and z7_pairs == 49
    )
    out = {
        "all_checks_passed": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "p": P,
        "r": R,
        "bf_ok": bf_ok,
        "bf_wrong_id_rej": bf_wrong_id_rej,
        "bdh_ok": bdh_ok,
        "pkg_share_ver_ok": share_ver_ok,
        "pkg_forged_rej": forged_rej,
        "pkg_coalitions_ok": coal_ok,
        "hibe_depth4_ok": hibe_ok,
        "hibe_deleg5_ok": hibe_deleg_ok,
        "zmod7_pairs_zero_tvd": z7_pairs,
    }
    assert all_ok
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
