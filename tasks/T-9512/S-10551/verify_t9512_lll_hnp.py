#!/usr/bin/env python3
r"""
T-9512 (D-06): Exact-integer LLL delta=3/4 vs delta=99/100 ECDSA HNP recovery
thresholds across ell in {2, 3, 4} known leading zero MSB nonce bits on a
certified 48-bit prime-order elliptic curve E/F_p.

Pure Python standard library, deterministic seeding (SEED = 9512), strictly
unreduced scalar multiplication (NO k %= r), exact-integer de Weger LLL with
100% verified Lovasz & size-reduction postconditions, 100% ECDSA signature
verification on every trial, and flat timing-free ECDLP_RESULT_JSON.
(Biased-nonce HNP only; makes no o(sqrt(r)) general ECDLP claim.)
"""

import json
import math
from operator import mul
import random
import sys
import time

SEED = 9512
TRIALS = 20
SWEEPS = {
    4: (13, 15, 17, 19),
    3: (18, 21, 24, 27),
    2: (27, 31, 35, 39),
}
CTRL_M = 35
DELTAS = (
    ("d75", 3, 4, 0.76),
    ("d99", 99, 100, 0.992),
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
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
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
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


def jac_dbl_a0(P, p: int):
    """Exact a=0 Jacobian doubling (0 inversions, verified in R982/T-9719)."""
    X1, Y1, Z1 = P
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    A = (X1 * X1) % p
    B = (Y1 * Y1) % p
    C = (B * B) % p
    D = (2 * (((X1 + B) * (X1 + B) - A - C) % p)) % p
    E = (3 * A) % p
    X3 = (E * E - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add_mixed(P, Q_aff, p: int):
    """Mixed Jacobian + affine addition (Z2 = 1, 0 inversions)."""
    X1, Y1, Z1 = P
    x2, y2 = Q_aff
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % p
    U2 = (x2 * Z1Z1) % p
    S2 = (y2 * Z1 * Z1Z1) % p
    H = (U2 - X1) % p
    R = (S2 - Y1) % p
    if H == 0:
        if R == 0:
            return jac_dbl_a0(P, p)
        return (1, 1, 0)
    HH = (H * H) % p
    HHH = (H * HH) % p
    V = (X1 * HH) % p
    X3 = (R * R - HHH - 2 * V) % p
    Y3 = (R * (V - X3) - Y1 * HHH) % p
    Z3 = (Z1 * H) % p
    return (X3, Y3, Z3)


def jac_to_aff(P, p: int):
    X, Y, Z = P
    if Z == 0:
        return None
    invZ = pow(Z, -1, p)
    invZ2 = (invZ * invZ) % p
    return ((X * invZ2) % p, (Y * invZ2 * invZ) % p)


def ec_mul_unreduced(k: int, P, p: int):
    """Strictly unreduced binary double-and-add in a=0 Jacobian coords (NO k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = (1, 1, 0)
    for bit in bin(k)[2:]:
        R = jac_dbl_a0(R, p)
        if bit == "1":
            R = jac_add_mixed(R, P, p)
    return jac_to_aff(R, p)


def certify_48bit_curve():
    """Certify 48-bit prime-order short Weierstrass curve y^2 = x^3 + b over p = 2^48 - c."""
    base = 1 << 48
    for c in range(1, 5000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        a, y = cornacchia_3(p)
        traces = (
            a, -a,
            (a + 3 * y) // 2, -(a + 3 * y) // 2,
            (a - 3 * y) // 2, -(a - 3 * y) // 2,
        )
        orders = [
            p + 1 - t for t in traces
            if is_prime(p + 1 - t) and (p + 1 - t) != p and (p + 1 - t) > (1 << 47)
        ]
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
    raise RuntimeError("No 48-bit prime-order curve found")


def dot(u, v) -> int:
    return sum(map(mul, u, v))


def round_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (num + (den >> 1)) // den
    return -((-num + (den >> 1)) // den)


def sub_scaled(Bk, Bl, q: int):
    if q == 1:
        return [a - b for a, b in zip(Bk, Bl)]
    if q == -1:
        return [a + b for a, b in zip(Bk, Bl)]
    return [a - q * b for a, b in zip(Bk, Bl)]


def fp_unimodular_prereduce(basis, delta_fp: float, max_swaps: int = 4000):
    """
    Stage-1 exact-integer unimodular pre-reduction guided by incremental float GSO.
    Every transformation on B is an exact integer row subtraction or row swap,
    preserving the exact Z-span before Stage-2 exact de Weger certification.
    """
    n = len(basis)
    B = [list(row) for row in basis]
    mu = [[0.0] * n for _ in range(n)]
    Bnorm = [0.0] * n
    gs = [None] * n
    isfinite = math.isfinite

    def recompute_gs_all() -> bool:
        for i in range(n):
            vi = [float(x) for x in B[i]]
            mi = mu[i]
            for j in range(i):
                bn = Bnorm[j]
                if bn <= 1e-12 or not isfinite(bn):
                    return False
                gj = gs[j]
                c = sum(map(mul, vi, gj)) / bn
                if not isfinite(c):
                    return False
                mi[j] = c
                if c != 0.0:
                    vi = [a - c * b for a, b in zip(vi, gj)]
            gs[i] = vi
            bn_i = sum(map(mul, vi, vi))
            if not isfinite(bn_i) or bn_i <= 1e-12:
                return False
            Bnorm[i] = bn_i
        return True

    if not recompute_gs_all():
        return B

    k = 1
    swaps = 0
    while k < n and swaps < max_swaps:
        mk = mu[k]
        c = mk[k - 1]
        if not isfinite(c) or abs(c) > 1e14:
            break
        if abs(c) > 0.5:
            q = int(round(c))
            if q != 0:
                B[k] = sub_scaled(B[k], B[k - 1], q)
                mk[k - 1] -= q
                ml = mu[k - 1]
                for j in range(k - 1):
                    mk[j] -= q * ml[j]
        mk_prev = mk[k - 1]
        if Bnorm[k] < (delta_fp - mk_prev * mk_prev) * Bnorm[k - 1]:
            B[k], B[k - 1] = B[k - 1], B[k]
            swaps += 1
            mu_old = mk_prev
            bn_k1 = Bnorm[k - 1]
            bn_new = Bnorm[k] + mu_old * mu_old * bn_k1
            if bn_new <= 1e-12 or not isfinite(bn_new):
                break
            mu_new = mu_old * bn_k1 / bn_new
            Bnorm[k] = Bnorm[k] * bn_k1 / bn_new
            Bnorm[k - 1] = bn_new
            mk[k - 1] = mu_new
            ml = mu[k - 1]
            for j in range(k - 1):
                mk[j], ml[j] = ml[j], mk[j]
            for i in range(k + 1, n):
                mi = mu[i]
                t_val = mi[k]
                mi[k] = mi[k - 1] - mu_old * t_val
                mi[k - 1] = t_val + mu_new * mi[k]
            if swaps % 500 == 0:
                if not recompute_gs_all():
                    break
            k = k - 1 if k > 1 else 1
        else:
            aborted = False
            for l in range(k - 2, -1, -1):
                cl = mk[l]
                if not isfinite(cl) or abs(cl) > 1e14:
                    aborted = True
                    break
                if abs(cl) > 0.5:
                    q = int(round(cl))
                    if q != 0:
                        B[k] = sub_scaled(B[k], B[l], q)
                        mk[l] -= q
                        ml = mu[l]
                        for j in range(l):
                            mk[j] -= q * ml[j]
            if aborted:
                break
            k += 1
    return B


def de_weger_lll(basis, delta_num: int, delta_den: int, delta_fp: float):
    """
    Two-stage exact-integer de Weger LLL for exact rational delta = delta_num / delta_den:
    Stage 1 applies unimodular float-GSO-guided exact integer pre-reduction;
    Stage 2 runs exact-integer incremental de Weger LLL and verifies 100% of
    exact Lovasz and size-reduction postconditions with zero floating-point trust.
    """
    basis = fp_unimodular_prereduce(basis, delta_fp=delta_fp)
    n = len(basis)
    B = [list(row) for row in basis]
    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]

    for i in range(n):
        Bi = B[i]
        li = lam[i]
        for j in range(i + 1):
            u = sum(map(mul, Bi, B[j]))
            lj = lam[j]
            for k in range(j):
                u = (d[k + 1] * u - li[k] * lj[k]) // d[k]
            if j < i:
                li[j] = u
            else:
                d[i + 1] = u

    def size_reduce(k: int, l: int):
        lk = lam[k]
        v = lk[l]
        dl1 = d[l + 1]
        if 2 * abs(v) > dl1:
            q = round_div(v, dl1)
            B[k] = sub_scaled(B[k], B[l], q)
            lk[l] = v - q * dl1
            ll = lam[l]
            for j in range(l):
                lk[j] -= q * ll[j]

    k = 1
    exact_swaps = 0
    while k < n:
        size_reduce(k, k - 1)
        lk_prev = lam[k][k - 1]
        if delta_den * (d[k + 1] * d[k - 1] + lk_prev * lk_prev) < delta_num * d[k] * d[k]:
            B[k], B[k - 1] = B[k - 1], B[k]
            lk = lam[k]
            lm = lam[k - 1]
            for j in range(k - 1):
                lk[j], lm[j] = lm[j], lk[j]
            dk_old = d[k]
            dk_new = (d[k + 1] * d[k - 1] + lk_prev * lk_prev) // dk_old
            dk1 = d[k + 1]
            for i in range(k + 1, n):
                li = lam[i]
                t = li[k]
                li[k] = (dk1 * li[k - 1] - lk_prev * t) // dk_old
                li[k - 1] = (dk_new * t + lk_prev * li[k]) // dk1
            d[k] = dk_new
            exact_swaps += 1
            k = k - 1 if k > 1 else 1
        else:
            for l in range(k - 2, -1, -1):
                size_reduce(k, l)
            k += 1

    # Verify 100% of exact Lovasz and size-reduction postconditions
    ok = True
    for i in range(1, n):
        li = lam[i]
        if delta_den * (d[i + 1] * d[i - 1] + li[i - 1] * li[i - 1]) < delta_num * d[i] * d[i]:
            ok = False
        for j in range(i):
            if 2 * abs(li[j]) > d[j + 1]:
                ok = False
    return B, ok, exact_swaps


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


def build_hnp_kannan_basis(sigs, ell: int, r: int):
    """
    Build exact-integer centered (m+2)-dim Kannan-embedded Nguyen-Shparlinski HNP
    basis for ell known zero MSB nonce bits (0 < k_i < floor(r / 2^ell)).
    Scale S = 2^(ell + 1) maps centered nonce residuals (k_i - B/2) into (-r, r),
    matching the scale of secret key d in (0, r) and embedding weight W = r // 2.
    """
    m = len(sigs)
    B_bound = r >> ell
    half_B = B_bound >> 1
    S = 1 << (ell + 1)
    W = r >> 1

    dim = m + 2
    basis = [[0] * dim for _ in range(dim)]
    for i in range(m):
        basis[i][i] = S * r
    for i, (h, r_sig, s_sig) in enumerate(sigs):
        inv_s = pow(s_sig, -1, r)
        t_i = (r_sig * inv_s) % r
        a_i = (-h * inv_s) % r
        a_c = (a_i + half_B) % r
        basis[m][i] = S * t_i
        basis[m + 1][i] = -S * a_c
    basis[m][m] = 1
    basis[m + 1][m + 1] = W
    return basis, W


def recover_key_from_reduced(red, m: int, W: int, r: int, G, Q, p: int):
    for row in red:
        emb = row[m + 1]
        if emb == W:
            cand = row[m] % r
        elif emb == -W:
            cand = (-row[m]) % r
        else:
            continue
        if cand != 0 and ec_mul_unreduced(cand, G, p) == Q:
            return cand
    return None


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    p, b, r, G = certify_48bit_curve()
    assert p.bit_length() == 48 and r.bit_length() == 48 and r > (1 << 47)

    print("=== T-9512: Exact-Integer LLL delta=3/4 vs delta=99/100 ECDSA HNP Thresholds ===")
    print(f"Certified 48-bit curve: E/F_p: y^2=x^3+{b}, p={p} (2^48-{(1<<48)-p}), r={r} ({r.bit_length()}b), [r]G=O ok")

    lll_runs = {"d75": 0, "d99": 0}
    lll_postcond_ok = {"d75": 0, "d99": 0}
    total_sigs_verified = 0
    total_keys_sig_verified = 0
    rates = {"d75": {}, "d99": {}}
    m_star = {"d75": {}, "d99": {}}

    for ell in (4, 3, 2):
        B_bound = r >> ell
        m0 = math.ceil(math.log2(r) / ell)
        print(f"\n--- ell = {ell} known MSB zero bits (k_i < {B_bound}, info-theoretic floor m0 = {m0}) ---")
        for m in SWEEPS[ell]:
            hits = {"d75": 0, "d99": 0}
            for _tr in range(TRIALS):
                d_true = rng.randrange(2, r - 1)
                Q = ec_mul_unreduced(d_true, G, p)
                sigs = []
                while len(sigs) < m:
                    h = rng.randrange(1, r)
                    k = rng.randrange(1, B_bound)
                    sig = ecdsa_sign(d_true, h, k, G, r, p)
                    if sig is not None:
                        sigs.append((h, sig[0], sig[1]))
                # Verify 100% of all m ECDSA signatures on every trial
                for h, r_sig, s_sig in sigs:
                    if ecdsa_verify(Q, h, r_sig, s_sig, G, r, p):
                        total_sigs_verified += 1
                    else:
                        violations += 1

                basis, W = build_hnp_kannan_basis(sigs, ell, r)
                # Run exact-integer LLL(3/4), then warm-start exact-integer LLL(99/100)
                # from the unimodularly equivalent LLL(3/4)-reduced basis of the same lattice.
                cur_basis = basis
                for tag, d_num, d_den, d_fp in DELTAS:
                    red, ok_lll, _sw = de_weger_lll(cur_basis, d_num, d_den, d_fp)
                    cur_basis = red
                    lll_runs[tag] += 1
                    if ok_lll:
                        lll_postcond_ok[tag] += 1
                    else:
                        violations += 1
                    d_rec = recover_key_from_reduced(red, m, W, r, G, Q, p)
                    if d_rec is not None:
                        if d_rec != d_true:
                            violations += 1
                        else:
                            # Cross-check recovered key against all m signatures directly
                            Q_rec = ec_mul_unreduced(d_rec, G, p)
                            if Q_rec != Q:
                                violations += 1
                            else:
                                # Algebraic nonce-consistency check on all m signatures
                                all_ok = True
                                for h, r_sig, s_sig in sigs:
                                    k_rec = (pow(s_sig, -1, r) * (h + r_sig * d_rec)) % r
                                    if not (0 < k_rec < B_bound):
                                        all_ok = False
                                        break
                                if all_ok:
                                    total_keys_sig_verified += 1
                                    hits[tag] += 1
                                else:
                                    violations += 1

            r75 = hits["d75"] / TRIALS
            r99 = hits["d99"] / TRIALS
            rates["d75"][(ell, m)] = r75
            rates["d99"][(ell, m)] = r99
            print(
                f"  ell={ell} m={m:2d}: delta=3/4 -> {hits['d75']:2d}/{TRIALS} ({100*r75:5.1f}%) | "
                f"delta=99/100 -> {hits['d99']:2d}/{TRIALS} ({100*r99:5.1f}%) | diff={100*(r99-r75):+5.1f}%"
            )

        for tag in ("d75", "d99"):
            ms_pass = [m for m in SWEEPS[ell] if rates[tag][(ell, m)] >= 0.90]
            m_star[tag][ell] = ms_pass[0] if ms_pass else -1

    # Unbiased l = 0 control at m = CTRL_M (20 paired trials, both deltas)
    ctrl_hits = {"d75": 0, "d99": 0}
    for _tr in range(TRIALS):
        d_true = rng.randrange(2, r - 1)
        Q = ec_mul_unreduced(d_true, G, p)
        sigs = []
        while len(sigs) < CTRL_M:
            h = rng.randrange(1, r)
            k = rng.randrange(1, r)
            sig = ecdsa_sign(d_true, h, k, G, r, p)
            if sig is not None:
                sigs.append((h, sig[0], sig[1]))
        for h, r_sig, s_sig in sigs:
            if ecdsa_verify(Q, h, r_sig, s_sig, G, r, p):
                total_sigs_verified += 1
            else:
                violations += 1
        # Use ell=2 lattice parameters on unbiased nonces
        basis, W = build_hnp_kannan_basis(sigs, 2, r)
        cur_basis = basis
        for tag, d_num, d_den, d_fp in DELTAS:
            red, ok_lll, _sw = de_weger_lll(cur_basis, d_num, d_den, d_fp)
            cur_basis = red
            lll_runs[tag] += 1
            if ok_lll:
                lll_postcond_ok[tag] += 1
            else:
                violations += 1
            d_rec = recover_key_from_reduced(red, CTRL_M, W, r, G, Q, p)
            if d_rec is not None:
                ctrl_hits[tag] += 1

    print(
        f"\nUnbiased control (ell=0, m={CTRL_M}): delta=3/4 -> {ctrl_hits['d75']}/{TRIALS}, "
        f"delta=99/100 -> {ctrl_hits['d99']}/{TRIALS}"
    )
    print(
        f"Empirical m*(ell) (>=90%): "
        f"ell=4 (m0=12): d75={m_star['d75'][4]}, d99={m_star['d99'][4]} | "
        f"ell=3 (m0=16): d75={m_star['d75'][3]}, d99={m_star['d99'][3]} | "
        f"ell=2 (m0=24): d75={m_star['d75'][2]}, d99={m_star['d99'][2]}"
    )

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9512_lll_hnp] elapsed={elapsed:.3f}s\n")

    result = {
        "ok": (
            violations == 0
            and lll_postcond_ok["d75"] == lll_runs["d75"]
            and lll_postcond_ok["d99"] == lll_runs["d99"]
            and ctrl_hits["d75"] == 0
            and ctrl_hits["d99"] == 0
        ),
        "seed": SEED,
        "prime_p": p,
        "curve_b": b,
        "order_r": r,
        "order_bits": r.bit_length(),
        "trials_per_cell": TRIALS,
        "lll_runs_d75": lll_runs["d75"],
        "lll_runs_d99": lll_runs["d99"],
        "lll_postcond_ok_d75": lll_postcond_ok["d75"],
        "lll_postcond_ok_d99": lll_postcond_ok["d99"],
        "ecdsa_sigs_verified": total_sigs_verified,
        "recovered_keys_verified": total_keys_sig_verified,
        "ctrl_m": CTRL_M,
        "ctrl_rate_d75": round(ctrl_hits["d75"] / TRIALS, 4),
        "ctrl_rate_d99": round(ctrl_hits["d99"] / TRIALS, 4),
        "m0_ell4": 12,
        "m0_ell3": 16,
        "m0_ell2": 24,
        "mstar_d75_ell4": m_star["d75"][4],
        "mstar_d99_ell4": m_star["d99"][4],
        "mstar_d75_ell3": m_star["d75"][3],
        "mstar_d99_ell3": m_star["d99"][3],
        "mstar_d75_ell2": m_star["d75"][2],
        "mstar_d99_ell2": m_star["d99"][2],
        "violations": violations,
    }
    for ell in (4, 3, 2):
        for m in SWEEPS[ell]:
            result[f"rate_d75_l{ell}_m{m}"] = round(rates["d75"][(ell, m)], 4)
            result[f"rate_d99_l{ell}_m{m}"] = round(rates["d99"][(ell, m)], 4)

    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)


if __name__ == "__main__":
    main()
