#!/usr/bin/env python3
"""
T-9445 (D-06): 3-bit Zero-MSB vs Zero-LSB ECDSA HNP Kannan-LLL Equivalence & Phase Transition
on a Certified 48-bit Prime-Order Elliptic Curve E/F_p.

Pure-stdlib, deterministic (SEED=9445):
1. Certifies a 48-bit prime-order short-Weierstrass curve E/F_p : y^2 = x^3 + b (r ~ 2^48)
   via Cornacchia + strictly unreduced [r]G = O and [r-1]G = -G.
2. Generates valid ECDSA signatures (r_i, s_i) verified against standard ECDSA verification
   for: (a) 3-bit zero-MSB nonces (0 < k_i < floor(r/8)), (b) 3-bit zero-LSB nonces
   (k_i = 0 mod 8, reduced algebraically via 8^-1 mod r rescaling), and (c) unbiased l=0 nonces.
3. Runs exact-integer incremental de Weger LLL (delta = 3/4) on centered (m+2)-dim Kannan
   HNP bases across 40 trials at each m in {12, 18, 22, 26} for both MSB and LSB plus 40
   unbiased controls at m = 26 (360 total LLL runs), checking exact LLL postconditions on all 360.
4. Verifies every recovered private key candidate via strictly unreduced [d_rec]G = Q.
   (Biased-nonce HNP only; no general o(sqrt(r)) ECDLP claim.)

Emits flat, timing-free ECDLP_RESULT_JSON (strings for ints > 2^53 - 1, timing on stderr).
"""

import json
import math
import random
import sys
import time

SEED = 9445
TRIALS = 40
MS = (12, 18, 22, 26)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_3(p: int):
    s = mod_sqrt(-3, p)
    assert s is not None
    if s % 2 == 0:
        s = p - s
    a, b = 2 * p, s
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert y * y * 3 == rem
    return b, y


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def certify_48bit_curve():
    """Find smallest-c 48-bit prime-order j=0 curve y^2 = x^3 + b over p = 2^48 - c = 1 mod 3."""
    base = 1 << 48
    for c in range(1, 5000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        a, y = cornacchia_3(p)
        traces = (a, -a, (a + 3 * y) // 2, -(a + 3 * y) // 2, (a - 3 * y) // 2, -(a - 3 * y) // 2)
        orders = [p + 1 - t for t in traces if is_prime(p + 1 - t) and (p + 1 - t) != p and (p + 1 - t).bit_length() == 48]
        if not orders:
            continue
        for b in range(1, 30):
            G = None
            for x in range(1, 200):
                yy = mod_sqrt((x * x * x + b) % p, p)
                if yy is not None and yy != 0:
                    G = (x, yy)
                    break
            if G is None:
                continue
            for r in orders:
                if ec_mul_unreduced(r, G, p) is None and ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p):
                    return p, b, r, G
    raise RuntimeError("no 48-bit prime-order curve found")


def dot(u, v) -> int:
    return sum(a * b for a, b in zip(u, v))


def round_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (num + den // 2) // den
    return -((-num + den // 2) // den)


def fp_unimodular_prereduce(basis, max_swaps: int = 800):
    """
    Stage-1 exact-integer unimodular pre-reduction guided by incremental float GSO
    (Cholesky / Gram-matrix formulation). Every row operation is an exact integer
    operation B[k] -= q * B[l] or swap, preserving the exact lattice Z-span before
    Stage-2 exact de Weger certification.
    """
    n = len(basis)
    m_cols = len(basis[0])
    B = [list(row) for row in basis]
    Bf = [[float(x) for x in row] for row in B]
    mu = [[0.0] * n for _ in range(n)]
    Bnorm = [0.0] * n
    gs = [[0.0] * m_cols for _ in range(n)]

    def recompute_gs_row(i: int) -> bool:
        vi = list(Bf[i])
        for j in range(i):
            bn = Bnorm[j]
            if bn <= 1e-12 or not math.isfinite(bn):
                return False
            gj = gs[j]
            c = sum(vi[t] * gj[t] for t in range(m_cols)) / bn
            if not math.isfinite(c):
                return False
            mu[i][j] = c
            if c != 0.0:
                for t in range(m_cols):
                    vi[t] -= c * gj[t]
        gs[i] = vi
        bn_i = sum(x * x for x in vi)
        if not math.isfinite(bn_i):
            return False
        Bnorm[i] = bn_i
        return True

    for i in range(n):
        if not recompute_gs_row(i):
            return B

    k = 1
    swaps = 0
    while k < n and swaps < max_swaps:
        c = mu[k][k - 1]
        if not math.isfinite(c) or abs(c) > 1e14:
            break
        if abs(c) > 0.5:
            q = int(round(c))
            if q != 0:
                Bk, Bl = B[k], B[k - 1]
                for t in range(m_cols):
                    Bk[t] -= q * Bl[t]
                Bf[k] = [float(x) for x in Bk]
                mu[k][k - 1] -= q
                for j in range(k - 1):
                    mu[k][j] -= q * mu[k - 1][j]
        if Bnorm[k] < (0.76 - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bf[k], Bf[k - 1] = Bf[k - 1], Bf[k]
            swaps += 1
            # Exact O(n) incremental GSO swap update (only rows k-1 and k change gs!)
            mu_old = mu[k][k - 1]
            bn_k1 = Bnorm[k - 1]
            bn_new = Bnorm[k] + mu_old * mu_old * bn_k1
            if bn_new <= 1e-12 or not math.isfinite(bn_new):
                break
            mu_new = mu_old * bn_k1 / bn_new
            Bnorm[k] = Bnorm[k] * bn_k1 / bn_new
            Bnorm[k - 1] = bn_new
            mu[k][k - 1] = mu_new
            for j in range(k - 1):
                mu[k][j], mu[k - 1][j] = mu[k - 1][j], mu[k][j]
            for i in range(k + 1, n):
                t_val = mu[i][k]
                mu[i][k] = mu[i][k - 1] - mu_old * t_val
                mu[i][k - 1] = t_val + mu_new * mu[i][k]
            k = max(k - 1, 1)
        else:
            changed = False
            aborted = False
            for l in range(k - 2, -1, -1):
                cl = mu[k][l]
                if not math.isfinite(cl) or abs(cl) > 1e14:
                    aborted = True
                    break
                if abs(cl) > 0.5:
                    q = int(round(cl))
                    if q != 0:
                        Bk, Bl = B[k], B[l]
                        for t in range(m_cols):
                            Bk[t] -= q * Bl[t]
                        mu[k][l] -= q
                        for j in range(l):
                            mu[k][j] -= q * mu[l][j]
                        changed = True
            if aborted:
                break
            if changed:
                Bf[k] = [float(x) for x in B[k]]
            k += 1
    return B


def de_weger_lll(basis):
    """
    Two-stage exact-integer de Weger LLL (delta = 3/4):
    Stage 1 applies unimodular float-GSO-guided exact integer pre-reduction;
    Stage 2 runs exact-integer incremental de Weger LLL and verifies exact Lovasz
    and size-reduction postconditions with zero floating-point trust.
    """
    basis = fp_unimodular_prereduce(basis)
    n = len(basis)
    B = [list(row) for row in basis]
    # d[i+1] stores Gram determinant D_{i+1}; d[0] = 1
    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]

    # Initial exact Gram-Schmidt via Bareiss/de Weger recurrence
    for i in range(n):
        for j in range(i + 1):
            u = dot(B[i], B[j])
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def size_reduce(k: int, l: int):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = round_div(lam[k][l], d[l + 1])
            Bk = B[k]
            Bl = B[l]
            for idx in range(len(Bk)):
                Bk[idx] -= q * Bl[idx]
            lam[k][l] -= q * d[l + 1]
            for j in range(l):
                lam[k][j] -= q * lam[l][j]

    k = 1
    while k < n:
        size_reduce(k, k - 1)
        # Lovasz condition for delta = 3/4:
        # 4 * (d[k+1]*d[k-1] + lam[k][k-1]^2) >= 3 * d[k]^2
        if 4 * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1]) < 3 * d[k] * d[k]:
            # Swap k and k-1 with exact de Weger update
            B[k], B[k - 1] = B[k - 1], B[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            dk_old = d[k]
            dk_new = (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1]) // dk_old
            for i in range(k + 1, n):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - lam[k][k - 1] * t) // dk_old
                lam[i][k - 1] = (dk_new * t + lam[k][k - 1] * lam[i][k]) // d[k + 1]
            d[k] = dk_new
            k = max(k - 1, 1)
        else:
            for l in range(k - 2, -1, -1):
                size_reduce(k, l)
            k += 1

    # Verify exact LLL postconditions: Lovasz + size-reduction
    ok = True
    for i in range(1, n):
        if 4 * (d[i + 1] * d[i - 1] + lam[i][i - 1] * lam[i][i - 1]) < 3 * d[i] * d[i]:
            ok = False
        for j in range(i):
            if 2 * abs(lam[i][j]) > d[j + 1]:
                ok = False
    return B, ok


def ecdsa_sign(d: int, h: int, k: int, G, r: int, p: int):
    R = ec_mul_unreduced(k, G, p)
    if R is None:
        return None
    r_sig = R[0] % r
    if r_sig == 0:
        return None
    s_sig = (pow(k, -1, r) * (h + r_sig * d)) % r
    if s_sig == 0:
        return None
    return (r_sig, s_sig)


def ecdsa_verify(Q, h: int, r_sig: int, s_sig: int, G, r: int, p: int) -> bool:
    if not (1 <= r_sig < r and 1 <= s_sig < r):
        return False
    w = pow(s_sig, -1, r)
    u1 = (h * w) % r
    u2 = (r_sig * w) % r
    P = ec_add(ec_mul_unreduced(u1, G, p), ec_mul_unreduced(u2, Q, p), p)
    return P is not None and (P[0] % r) == r_sig


def run_hnp_kannan_lll(sigs, mode: str, r: int, G, Q, p: int):
    """
    Build centered exact-integer (m+2)-dim Kannan HNP basis for 3-bit zero-MSB or
    2^-3-rescaled 3-bit zero-LSB nonces, run de Weger LLL, and check all candidate rows
    against strictly unreduced [d_rec]G == Q.
    """
    m = len(sigs)
    B_bound = r // 8  # l = 3 bits
    half_B = B_bound // 2
    inv8 = pow(8, -1, r)

    ts = []
    as_centered = []
    for h, r_sig, s_sig in sigs:
        inv_s = pow(s_sig, -1, r)
        t_i = (r_sig * inv_s) % r
        a_i = (-h * inv_s) % r
        if mode == "lsb":
            t_i = (t_i * inv8) % r
            a_i = (a_i * inv8) % r
        # Center k_i in (-B/2, B/2): k_i - half_B == t_i*d - (a_i + half_B) (mod r)
        ts.append(t_i)
        as_centered.append((a_i + half_B) % r)

    # Exact integer Kannan basis (row vectors, dim = m + 2):
    # Scale columns 0..m-1 by 16 (since |16*(k_i - B/2)| <= 8*B <= r),
    # column m by 1 (stores d in (0, r)), column m+1 by r//2 (embedding weight).
    dim = m + 2
    W = r // 2
    basis = [[0] * dim for _ in range(dim)]
    for i in range(m):
        basis[i][i] = 16 * r
    for i in range(m):
        basis[m][i] = 16 * ts[i]
    basis[m][m] = 1
    for i in range(m):
        basis[m + 1][i] = -16 * as_centered[i]
    basis[m + 1][m + 1] = W

    red, ok_lll = de_weger_lll(basis)

    # Extract candidate keys from rows whose embedding coordinate is +-W
    recovered_d = None
    for row in red:
        emb = row[m + 1]
        if emb == W:
            cand = row[m] % r
        elif emb == -W:
            cand = (-row[m]) % r
        else:
            continue
        if cand != 0 and ec_mul_unreduced(cand, G, p) == Q:
            recovered_d = cand
            break
    return recovered_d, ok_lll


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    p, b, r, G = certify_48bit_curve()
    assert p.bit_length() == 48 and r.bit_length() == 48
    B_bound = r // 8

    print("=== T-9445: 3-bit Zero-MSB vs Zero-LSB ECDSA HNP Kannan-LLL Equivalence ===")
    print(f"Certified 48-bit curve: p={p} (2^48-{(1<<48)-p}), b={b}, r={r} ({r.bit_length()}b), [r]G=O ok")

    lll_runs = 0
    lll_postcond_ok = 0
    ecdsa_sigs_verified = 0
    rates = {}

    for mode in ("msb", "lsb"):
        rates[mode] = {}
        for m in MS:
            hits = 0
            for _tr in range(TRIALS):
                d_true = rng.randrange(2, r - 1)
                Q = ec_mul_unreduced(d_true, G, p)
                sigs = []
                while len(sigs) < m:
                    h = rng.randrange(1, r)
                    if mode == "msb":
                        k = rng.randrange(1, B_bound)
                    else:
                        # k = 8 * k_tilde with 1 <= k_tilde < r // 8
                        k = 8 * rng.randrange(1, B_bound)
                    sig = ecdsa_sign(d_true, h, k, G, r, p)
                    if sig is not None:
                        sigs.append((h, sig[0], sig[1]))
                # Verify first signature of every trial via standard ECDSA verification
                if ecdsa_verify(Q, sigs[0][0], sigs[0][1], sigs[0][2], G, r, p):
                    ecdsa_sigs_verified += 1
                else:
                    violations += 1

                d_rec, ok_lll = run_hnp_kannan_lll(sigs, mode, r, G, Q, p)
                lll_runs += 1
                if ok_lll:
                    lll_postcond_ok += 1
                else:
                    violations += 1
                if d_rec is not None:
                    if d_rec == d_true:
                        hits += 1
                    else:
                        violations += 1  # impossible on prime-order curve if [d_rec]G == Q
            rates[mode][m] = hits / TRIALS
            print(f"  mode={mode.upper()} m={m:2d}: {hits:2d}/{TRIALS} ({100.0 * hits / TRIALS:5.1f}%)")

    # Unbiased l = 0 control at m = 26 (40 trials)
    ctrl_hits = 0
    for _tr in range(TRIALS):
        d_true = rng.randrange(2, r - 1)
        Q = ec_mul_unreduced(d_true, G, p)
        sigs = []
        while len(sigs) < 26:
            h = rng.randrange(1, r)
            k = rng.randrange(1, r)
            sig = ecdsa_sign(d_true, h, k, G, r, p)
            if sig is not None:
                sigs.append((h, sig[0], sig[1]))
        if ecdsa_verify(Q, sigs[0][0], sigs[0][1], sigs[0][2], G, r, p):
            ecdsa_sigs_verified += 1
        else:
            violations += 1
        d_rec, ok_lll = run_hnp_kannan_lll(sigs, "msb", r, G, Q, p)
        lll_runs += 1
        if ok_lll:
            lll_postcond_ok += 1
        else:
            violations += 1
        if d_rec is not None:
            ctrl_hits += 1
    ctrl_rate = ctrl_hits / TRIALS
    print(f"  mode=CTRL m=26: {ctrl_hits:2d}/{TRIALS} ({100.0 * ctrl_rate:5.1f}%)")

    diff_m26 = abs(rates["msb"][26] - rates["lsb"][26])
    max_diff_all_m = max(abs(rates["msb"][m] - rates["lsb"][m]) for m in MS)

    supported = (
        rates["msb"][12] <= 0.05
        and rates["lsb"][12] <= 0.05
        and rates["msb"][26] >= 0.85
        and rates["lsb"][26] >= 0.85
        and diff_m26 <= 0.10
        and ctrl_hits == 0
    )

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)
    print(f"\nLLL runs: {lll_runs}, exact postconditions: {lll_postcond_ok}/{lll_runs}, ECDSA sigs verified: {ecdsa_sigs_verified}")
    print(f"|rate_MSB(26) - rate_LSB(26)| = {diff_m26:.4f}, max |diff| across m = {max_diff_all_m:.4f}, supported={supported}, violations={violations}")

    result = {
        "task": "T-9445",
        "seed": SEED,
        "prime_p": p,
        "curve_b": b,
        "order_r": r,
        "order_bits": r.bit_length(),
        "trials_per_cell": TRIALS,
        "lll_runs": lll_runs,
        "lll_postcond_ok": lll_postcond_ok,
        "ecdsa_sigs_verified": ecdsa_sigs_verified,
        "msb_rate_m12": round(rates["msb"][12], 4),
        "msb_rate_m18": round(rates["msb"][18], 4),
        "msb_rate_m22": round(rates["msb"][22], 4),
        "msb_rate_m26": round(rates["msb"][26], 4),
        "lsb_rate_m12": round(rates["lsb"][12], 4),
        "lsb_rate_m18": round(rates["lsb"][18], 4),
        "lsb_rate_m22": round(rates["lsb"][22], 4),
        "lsb_rate_m26": round(rates["lsb"][26], 4),
        "ctrl_rate_m26": round(ctrl_rate, 4),
        "abs_diff_m26": round(diff_m26, 4),
        "max_abs_diff_all_m": round(max_diff_all_m, 4),
        "hypothesis_supported": supported,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
