#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9342 (D-06):
Kannan-embedded exact-integer de Weger LLL (delta = 3/4) Hidden Number Problem
attack on 64-bit ECDSA with l = 4 zero-MSB biased nonces across m in {14, 18, 24}
signatures (20 deterministic trials each = 60 exact-integer LLL reductions)."""

import json
import math
import random
import sys
import time

SEED = 9342
L_LEAK = 4
M_LIST = (14, 18, 24)
N_TRIALS = 20


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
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


def tonelli_shanks(n: int, p: int):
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
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_3(p: int):
    sq = tonelli_shanks(-3 % p, p)
    if sq % 2 == 0:
        sq = p - sq
    a, b = 2 * p, sq
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    s = math.isqrt(rem // 3)
    assert b * b + 3 * s * s == 4 * p
    return b, s


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    # Intentionally NO k %= r so [r]G = O and [d_rec]G = Q_pub are genuinely tested.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, p)
        acc = ec_add(acc, acc, p)
        k >>= 1
    return res


def find_certified_64bit_curve():
    """Certify a 64-bit prime-order curve E_b/F_p : y^2 = x^3 + b (p = 2^64 - c = 1 mod 3)
    with exact 64-bit prime order r, verified via Cornacchia + Hasse + unreduced [r]G = O."""
    base = 1 << 64
    for c in range(1, 50000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        L, S = cornacchia_4p_3(p)
        cand_orders = sorted({
            p + 1 + L,
            p + 1 - L,
            p + 1 + (L + 3 * S) // 2,
            p + 1 - (L + 3 * S) // 2,
            p + 1 + (L - 3 * S) // 2,
            p + 1 - (L - 3 * S) // 2,
        })
        prime_orders = [r for r in cand_orders if r.bit_length() == 64 and is_prime(r) and r != p]
        if not prime_orders:
            continue
        for b in range(1, 32):
            P = None
            for x in range(1, 200):
                y = tonelli_shanks((x * x * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            matched = [r for r in prime_orders if ec_mul(r, P, p) is None]
            if len(matched) == 1:
                r = matched[0]
                assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                assert ec_mul(r - 1, P, p) == ec_neg(P, p)
                return p, b, r, P
    raise RuntimeError("Failed to find 64-bit prime-order curve")


def nearest_int_div(num: int, den: int) -> int:
    assert den > 0
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def dot(u, v) -> int:
    return sum(a * b for a, b in zip(u, v))


def exact_gs_gram(B):
    """Compute exact integer de Weger Gram determinants d[0..n] and lam[i][j] from scratch."""
    n = len(B)
    d = [0] * (n + 1)
    d[0] = 1
    lam = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            u = dot(B[i], B[j])
            for t in range(j):
                num = d[t + 1] * u - lam[i][t] * lam[j][t]
                assert num % d[t] == 0
                u = num // d[t]
            if j < i:
                lam[i][j] = u
            else:
                assert u > 0
                d[i + 1] = u
    return d, lam


def de_weger_lll(basis):
    """Pure-integer de Weger LLL (delta = 3/4, Cohen Algorithm 2.6.7, zero floats)."""
    B = [row[:] for row in basis]
    n = len(B)
    dim = len(B[0])
    d = [0] * (n + 1)
    d[0] = 1
    lam = [[0] * n for _ in range(n)]

    def compute_row(i: int):
        for j in range(i + 1):
            u = dot(B[i], B[j])
            for t in range(j):
                u = (d[t + 1] * u - lam[i][t] * lam[j][t]) // d[t]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def red(k: int, l: int):
        dl1 = d[l + 1]
        val = lam[k][l]
        if 2 * abs(val) > dl1:
            q = nearest_int_div(val, dl1)
            bk = B[k]
            bl = B[l]
            for c in range(dim):
                bk[c] -= q * bl[c]
            lam[k][l] -= q * dl1
            lk = lam[k]
            ll = lam[l]
            for t in range(l):
                lk[t] -= q * ll[t]

    def swap(k: int, kmax: int):
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        L = lam[k][k - 1]
        dk = d[k]
        dk1 = d[k + 1]
        dkm1 = d[k - 1]
        B_new = (dkm1 * dk1 + L * L) // dk
        for i in range(k + 1, kmax + 1):
            t_val = lam[i][k]
            old_km1 = lam[i][k - 1]
            lam[i][k] = (dk1 * old_km1 - L * t_val) // dk
            lam[i][k - 1] = (dkm1 * t_val + L * old_km1) // dk
        d[k] = B_new

    compute_row(0)
    k = 1
    kmax = 0
    while k < n:
        if k > kmax:
            kmax = k
            compute_row(k)
        red(k, k - 1)
        if 4 * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1]) < 3 * d[k] * d[k]:
            swap(k, kmax)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B


def verify_lll_postconditions(B) -> bool:
    """Independently recompute exact Gram determinants from scratch and check
    exact size-reduction and Lovasz (delta = 3/4) conditions."""
    n = len(B)
    d, lam = exact_gs_gram(B)
    for i in range(n):
        for j in range(i):
            if 2 * abs(lam[i][j]) > d[j + 1]:
                return False
    for k in range(1, n):
        if 4 * (d[k + 1] * d[k - 1] + lam[k][k - 1] ** 2) < 3 * d[k] ** 2:
            return False
    return True


def build_kannan_hnp_basis(t_list, a_list, r: int, scale: int, w_k: int):
    """Build (m+2)-dimensional balanced Kannan-embedded HNP lattice basis:
    Rows 0..m-1: scale*r on diag i;
    Row m:       (scale*t_0, ..., scale*t_{m-1}, 1, 0);
    Row m+1:     (scale*a_0, ..., scale*a_{m-1}, 0, w_k)."""
    m = len(t_list)
    dim = m + 2
    B = [[0] * dim for _ in range(dim)]
    sr = scale * r
    for i in range(m):
        B[i][i] = sr
        B[m][i] = scale * t_list[i]
        B[m + 1][i] = scale * a_list[i]
    B[m][m] = 1
    B[m + 1][m + 1] = w_k
    return B


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    p, b, r, G = find_certified_64bit_curve()
    assert p.bit_length() == 64 and r.bit_length() == 64
    B_nonce = r >> L_LEAK  # upper bound on l=4 zero-MSB nonce: 0 < k_i < r / 16
    half_B = B_nonce >> 1
    half_r = r >> 1
    scale = 1 << L_LEAK  # 16: maps centered e_i in [-r/32, r/32] to [-r/2, r/2]
    w_k = r // 3  # balanced Kannan weight matching RMS(16*e_i) ~= r/(2*sqrt(3)) ~= 0.289*r

    violations = 0
    lll_checks_passed = 0
    false_positives = 0
    rates = {}
    recovered_counts = {}

    for m in M_LIST:
        rec_count = 0
        for _ in range(N_TRIALS):
            d_priv = rng.randrange(1, r)
            Q_pub = ec_mul(d_priv, G, p)

            # Generate m ECDSA signatures with l=4 zero-MSB nonces 0 < k_i < r / 16
            t_list = []
            a_list = []
            for _ in range(m):
                while True:
                    k_i = rng.randrange(1, B_nonce)
                    R_i = ec_mul(k_i, G, p)
                    rx = R_i[0] % r
                    if rx == 0:
                        continue
                    h_i = rng.randrange(1, r)
                    s_i = (pow(k_i, -1, r) * (h_i + rx * d_priv)) % r
                    if s_i != 0:
                        break
                inv_s = pow(s_i, -1, r)
                t_i = (inv_s * rx) % r
                u_i = (inv_s * h_i) % r
                # Verify k_i = u_i + t_i * d_priv (mod r)
                if (u_i + t_i * d_priv - k_i) % r != 0:
                    violations += 1
                # Center both error e_i = k_i - half_B and private key d' = d_priv - half_r
                a_i = (u_i - half_B + t_i * half_r) % r
                t_list.append(t_i)
                a_list.append(a_i)

            basis = build_kannan_hnp_basis(t_list, a_list, r, scale, w_k)
            reduced = de_weger_lll(basis)
            if verify_lll_postconditions(reduced):
                lll_checks_passed += 1
            else:
                violations += 1

            # Extract private key from any vector with |v[m+1]| == w_k
            found_d = None
            for row in reduced:
                if row[m + 1] == w_k:
                    d_cand = (row[m] + half_r) % r
                elif row[m + 1] == -w_k:
                    d_cand = (-row[m] + half_r) % r
                else:
                    continue
                if d_cand != 0 and ec_mul(d_cand, G, p) == Q_pub:
                    found_d = d_cand
                    break
            if found_d is not None:
                if found_d != d_priv:
                    false_positives += 1
                    violations += 1
                else:
                    rec_count += 1

        rate = rec_count / N_TRIALS
        recovered_counts[m] = rec_count
        rates[m] = rate
        print(
            f"[m={m:2d}] recovered {rec_count}/{N_TRIALS} ({100.0*rate:.1f}%)",
            file=sys.stderr,
        )

    supports = (rates[24] >= 0.90) and (rates[14] <= 0.10)
    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9342_hnp4.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "p_str": str(p),
        "p_bits": p.bit_length(),
        "b": b,
        "r_str": str(r),
        "r_bits": r.bit_length(),
        "leak_bits_l": L_LEAK,
        "trials_per_m": N_TRIALS,
        "total_lll_trials": N_TRIALS * len(M_LIST),
        "lll_postconditions_passed": lll_checks_passed,
        "recovered_m14": recovered_counts[14],
        "rate_m14": round(rates[14], 4),
        "recovered_m18": recovered_counts[18],
        "rate_m18": round(rates[18], 4),
        "recovered_m24": recovered_counts[24],
        "rate_m24": round(rates[24], 4),
        "false_positives": false_positives,
        "hypothesis_supported": supports,
        "verdict": "supports" if supports else "refutes",
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
