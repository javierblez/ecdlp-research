#!/usr/bin/env python3
"""
T-2509 (R52.3): Blind real-EC shared-secret G6-quotient DP Pollard-rho + CRT recovery
on three certified pairwise-coprime prime-order j=0 pseudo-Mersenne curves (16, 18, 20-bit).

Pure Python stdlib only (<120s, stdout JSON <6 KB).
NOTE: The large speedup over single-curve sqrt(pi*(prod r_i)/12) arises SOLELY from
shared-secret key reuse across multiple curves (CRT product); each individual curve
remains Theta(sqrt(r_i)) with no o(sqrt(r)) general-ECDLP claim.
"""
from __future__ import annotations

import hashlib
import json
import math
import statistics
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli(n: int, p: int):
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
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k: int, P, p: int):
    assert k >= 0
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_j0_prime_order_curve(p_bits: int, exclude_r=()):
    """Find certified prime-order j=0 pseudo-Mersenne curve y^2 = x^3 + b over F_p (p=r=1 mod 3)."""
    base = 1 << p_bits
    for delta in range(1, 5000):
        p = base - delta
        if p.bit_length() != p_bits or p % 3 != 1 or not is_prime(p):
            continue
        s3 = tonelli(p - 3, p)
        if s3 is None:
            continue
        if s3 % 2 == 0:
            s3 = p - s3
        r0, r1 = 2 * p, s3
        lim = math.isqrt(4 * p)
        while r1 > lim:
            r0, r1 = r1, r0 % r1
        rem = 4 * p - r1 * r1
        if rem % 3 != 0:
            continue
        y = math.isqrt(rem // 3)
        if 3 * y * y != rem:
            continue
        t = r1
        orders = [
            p + 1 - t, p + 1 + t,
            p + 1 - (t + 3 * y) // 2, p + 1 + (t + 3 * y) // 2,
            p + 1 - (t - 3 * y) // 2, p + 1 + (t - 3 * y) // 2,
        ]
        for r in orders:
            if r in exclude_r or r % 3 != 1 or not is_prime(r):
                continue
            if abs(r - (p + 1)) > 2 * math.isqrt(p):
                continue
            for b in range(1, 60):
                for x in range(1, 50):
                    yy = tonelli((x * x * x + b) % p, p)
                    if yy is None or yy == 0:
                        continue
                    P = (x, yy)
                    if ec_mul(r, P, p) is not None:
                        break
                    # Verify generator and non-identity
                    assert ec_mul(r - 1, P, p) == (P[0], (-P[1]) % p)
                    # Find beta (beta^3 = 1 mod p, beta != 1)
                    beta = None
                    for g in range(2, 60):
                        cand = pow(g, (p - 1) // 3, p)
                        if cand != 1 and pow(cand, 3, p) == 1:
                            beta = cand
                            break
                    assert beta is not None and pow(beta, 3, p) == 1 and beta != 1
                    # Find lam (lam^2 + lam + 1 = 0 mod r) with phi(P) == [lam]P
                    s3r = tonelli(r - 3, r)
                    lam1 = ((-1 + s3r) * pow(2, -1, r)) % r
                    lam2 = ((-1 - s3r) * pow(2, -1, r)) % r
                    phiP = ((beta * P[0]) % p, P[1])
                    if ec_mul(lam1, P, p) == phiP:
                        lam = lam1
                    else:
                        lam = lam2
                    assert (lam * lam + lam + 1) % r == 0
                    assert ec_mul(lam, P, p) == phiP
                    return {
                        "p_bits": p_bits, "p": p, "delta": delta, "b": b,
                        "r": r, "r_bits": r.bit_length(), "P": P,
                        "beta": beta, "lam": lam,
                    }
    raise RuntimeError(f"No j=0 curve found for p_bits={p_bits}")


def g6_canonical(Pt, p, beta, beta2):
    x, y = Pt
    xs = (x, (x * beta) % p, (x * beta2) % p)
    min_x, k_idx = xs[0], 0
    if xs[1] < min_x:
        min_x, k_idx = xs[1], 1
    if xs[2] < min_x:
        min_x, k_idx = xs[2], 2
    neg_y = (-y) % p
    if y <= neg_y:
        return (min_x, y), (k_idx, 1)
    return (min_x, neg_y), (k_idx, -1)


def blind_g6_dp_rho(curve, Q, seed_tag: str, db_bits: int, J: int = 32):
    """
    Strictly blind G6-quotient distinguished-point r-adding Pollard-rho on y^2 = x^3 + b.
    Receives ONLY (curve, Q, seed_tag) — NEVER the secret scalar n.
    Counts all walk additions + incremental 1-add DP restarts.
    """
    p, r, P, beta, lam = curve["p"], curve["r"], curve["P"], curve["beta"], curve["lam"]
    beta2 = (beta * beta) % p
    lam_pows = (1, lam, (lam * lam) % r)

    def hsc(*args):
        return int.from_bytes(hashlib.sha256(repr((seed_tag,) + args).encode()).digest(), "big") % r

    jumps = []
    for i in range(J):
        ca = 1 + hsc("ja", i) % (r - 1)
        cb = hsc("jb", i)
        jpt = ec_add(ec_mul(ca, P, p), ec_mul(cb, Q, p), p)
        jumps.append((jpt, ca, cb))

    j_mask = J - 1
    dp_mask = (1 << db_bits) - 1
    max_trail = 24 * (1 << db_bits)
    dp_table = {}
    total_ops = 0
    trial = 0

    sa_cur = 1 + hsc("sa0") % (r - 1)
    sb_cur = 1 + hsc("sb0") % (r - 1)
    sa_step = 1 + hsc("sastep") % (r - 1)
    sb_step = 1 + hsc("sbstep") % (r - 1)
    S_pt = ec_add(ec_mul(sa_cur, P, p), ec_mul(sb_cur, Q, p), p)
    S_step = ec_add(ec_mul(sa_step, P, p), ec_mul(sb_step, Q, p), p)

    while True:
        trial += 1
        if trial > 1:
            S_pt = ec_add(S_pt, S_step, p)
            sa_cur = (sa_cur + sa_step) % r
            sb_cur = (sb_cur + sb_step) % r
            total_ops += 1
        X = S_pt
        a_cur = sa_cur
        b_cur = sb_cur
        if X is None:
            if b_cur != 0:
                n_rec = ((-a_cur) * pow(b_cur, -1, r)) % r
                if ec_mul(n_rec, P, p) == Q:
                    return n_rec, total_ops
            continue

        X, (k_idx, sgn) = g6_canonical(X, p, beta, beta2)
        u = (sgn * lam_pows[k_idx]) % r
        a_cur = (a_cur * u) % r
        b_cur = (b_cur * u) % r
        prev_x = None

        for _ in range(max_trail):
            cx = X[0]
            if (cx & dp_mask) == 0:
                prev = dp_table.get(cx)
                if prev is None:
                    dp_table[cx] = (a_cur, b_cur)
                else:
                    a0, b0 = prev
                    db = (b_cur - b0) % r
                    if db != 0:
                        n_rec = ((a0 - a_cur) * pow(db, -1, r)) % r
                        if ec_mul(n_rec, P, p) == Q:
                            return n_rec, total_ops
                break

            idx = cx & j_mask
            jpt, ja, jb = jumps[idx]
            X_next = ec_add(X, jpt, p)
            total_ops += 1
            if X_next is None:
                a_t = (a_cur + ja) % r
                b_t = (b_cur + jb) % r
                if b_t != 0:
                    n_rec = ((-a_t) * pow(b_t, -1, r)) % r
                    if ec_mul(n_rec, P, p) == Q:
                        return n_rec, total_ops
                break
            X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            if prev_x is not None and X_next[0] == prev_x:
                idx = (idx + 1) & j_mask
                jpt, ja, jb = jumps[idx]
                X_next = ec_add(X, jpt, p)
                total_ops += 1
                if X_next is None:
                    break
                X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            u = (sgn * lam_pows[k_idx]) % r
            prev_x = cx
            X = X_next
            a_cur = ((a_cur + ja) * u) % r
            b_cur = ((b_cur + jb) * u) % r


def crt_pair(a1: int, r1: int, a2: int, r2: int) -> int:
    inv = pow(r1, -1, r2)
    t = ((a2 - a1) * inv) % r2
    return a1 + r1 * t


def crt_list(rems, mods) -> int:
    x, M = rems[0] % mods[0], mods[0]
    for ai, ri in zip(rems[1:], mods[1:]):
        x = crt_pair(x, M, ai % ri, ri)
        M *= ri
    return x


def run_suite(label: str, curves_sub, db_map, n_trials: int):
    R_prod = 1
    for c in curves_sub:
        R_prod *= c["r"]
    sum_theory = sum(math.sqrt(math.pi * c["r"] / 12.0) for c in curves_sub)
    single_theory = math.sqrt(math.pi * R_prod / 12.0)

    ops_list = []
    certs = 0
    for s in range(1, n_trials + 1):
        h = hashlib.sha256(f"T2509:{label}:s{s}".encode()).digest()
        n_sec = 1 + (int.from_bytes(h, "big") % (R_prod - 1))
        # Ensure non-zero mod each r_i so Q_i != O
        while any(n_sec % c["r"] == 0 for c in curves_sub):
            n_sec = (n_sec + 1) % R_prod
            if n_sec == 0:
                n_sec = 1

        Qs = [ec_mul(n_sec % c["r"], c["P"], c["p"]) for c in curves_sub]
        rems = []
        tot_ops = 0
        for idx_c, (c, Q) in enumerate(zip(curves_sub, Qs)):
            a_i, ops_i = blind_g6_dp_rho(c, Q, f"T2509:{label}:s{s}:c{idx_c}", db_map[c["p_bits"]])
            assert ec_mul(a_i, c["P"], c["p"]) == Q
            rems.append(a_i)
            tot_ops += ops_i

        n_rec = crt_list(rems, [c["r"] for c in curves_sub])
        assert n_rec == n_sec
        # Verify reconstructed full 35-55-bit secret n_rec satisfies [n_rec]P_i == Q_i on EVERY curve
        for c, Q in zip(curves_sub, Qs):
            assert ec_mul(n_rec, c["P"], c["p"]) == Q
            certs += 1
        ops_list.append(tot_ops)

    mean_ops = statistics.mean(ops_list)
    sd_ops = statistics.stdev(ops_list)
    return {
        "suite": label,
        "product_bits": R_prod.bit_length(),
        "trials": n_trials,
        "curve_certs_verified": certs,
        "mean_total_ops": round(mean_ops, 2),
        "sd_total_ops": round(sd_ops, 2),
        "sum_sqrt_theory": round(sum_theory, 2),
        "ratio_vs_sum_theory": round(mean_ops / sum_theory, 4),
        "single_curve_prod_theory": round(single_theory, 2),
        "crt_reuse_separation_x": round(single_theory / mean_ops, 2),
    }


def main():
    t0 = time.perf_counter()
    c16 = find_j0_prime_order_curve(16)
    c18 = find_j0_prime_order_curve(18, exclude_r=(c16["r"],))
    c20 = find_j0_prime_order_curve(20, exclude_r=(c16["r"], c18["r"]))
    curves = [c16, c18, c20]

    # Verify pairwise coprimality
    assert math.gcd(c16["r"], c18["r"]) == 1
    assert math.gcd(c16["r"], c20["r"]) == 1
    assert math.gcd(c18["r"], c20["r"]) == 1
    prod_r = c16["r"] * c18["r"] * c20["r"]

    db_map = {16: 3, 18: 4, 20: 5}
    s_16_18 = run_suite("pair_16_18", [c16, c18], db_map, n_trials=100)
    s_16_20 = run_suite("pair_16_20", [c16, c20], db_map, n_trials=100)
    s_18_20 = run_suite("pair_18_20", [c18, c20], db_map, n_trials=100)
    s_triple = run_suite("triple_16_18_20", [c16, c18, c20], db_map, n_trials=100)

    suites = [s_16_18, s_16_20, s_18_20, s_triple]
    total_shared_solves = sum(s["trials"] for s in suites)
    total_curve_certs = sum(s["curve_certs_verified"] for s in suites)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "curves_certified": 3,
        "curves": [
            {
                "p_bits": c["p_bits"], "p": c["p"], "delta": c["delta"], "b": c["b"],
                "r": c["r"], "r_bits": c["r_bits"], "beta": c["beta"], "lam": c["lam"],
            }
            for c in curves
        ],
        "triple_product_bits": prod_r.bit_length(),
        "total_shared_secret_solves": total_shared_solves,
        "total_curve_certs_verified": total_curve_certs,
        "suites": suites,
        "no_sub_sqrt_general_ecdlp_claim": True,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
