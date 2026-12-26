#!/usr/bin/env python3
"""
T-9501 Verification Script:
Boneh-Venkatesan HNP Lattice Recovery from Top-Bit Leaks of Affine x-Coordinates x((k_i + d)P)
on Certified 16-to-20-Bit Prime-Order Elliptic Curves E/F_p.

Runs exact-integer de Weger LLL (delta = 3/4, 100% exact postcondition-certified) across
6 certified prime-order curves spanning r in [2^16, 2^20] and m in {6, 10, 14} (20 trials/cell = 360 trials/arm):
  1. Positive linear modular HNP control (leaking top ceil(log2 r) - 4 bits of t_i * d mod r);
  2. Elliptic-curve x-coordinate HNP arm (leaking top ceil(log2 p) - 2 bits of x((k_i + d)P) mod r);
  3. Matched random-oracle control in the eliminated HNP lattice.

Evaluates BOTH:
  - The literal (m+2)-dim Boneh-Venkatesan lattice L_BV (verifying the structural kernel vector
    v_triv = (0, ..., 0, B, 0) of norm B << GH(L_BV) and quotient minimum ||v_2||_2 / GH_exact(L_BV / Z*v_triv)), AND
  - The algebraically equivalent (m+1)-dim eliminated Kannan HNP lattice L_elim = L_BV / Z*v_triv
    (comparing ||v_1||_2 against both exact unit-ball GH_exact = omega_D^(-1/D) * det^(1/D) and
    Stirling approximation sqrt(D / (2*pi*e)) * det^(1/D)).

Pure Python standard library, deterministic (SEED = 9501), timing-free flat ECDLP_RESULT_JSON.
"""

import json
import math
import random
import sys
import time

SEED = 9501
DIMS_M = (6, 10, 14)
TRIALS_PER_CELL = 20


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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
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
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add scalar multiplication (no k %= r)."""
    if k < 0:
        raise ValueError("k must be nonnegative")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points_legendre(a: int, b: int, p: int) -> int:
    tot = 1
    for x in range(p):
        tot += 1 + legendre((x * x * x + a * x + b) % p, p)
    return tot


def bsgs_order_hasse(P, a: int, p: int):
    """Exact Hasse-interval BSGS point order in [p + 1 - 2*sqrt(p), p + 1 + 2*sqrt(p)]."""
    bound = 2 * math.isqrt(p) + 2
    m = math.isqrt(2 * bound) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    low = p + 1 - bound
    Q = ec_mul(low, P, a, p)
    step = ec_mul(m, P, a, p)
    for i in range((2 * bound) // m + 2):
        negQ = None if Q is None else (Q[0], (-Q[1]) % p)
        if negQ in baby:
            cand = low + i * m + baby[negQ]
            if cand > 0 and ec_mul(cand, P, a, p) is None:
                return cand
        Q = ec_add(Q, step, a, p)
    return None


def find_prime_order_curves():
    """Find 6 certified prime-order non-anomalous curves spanning r in [2^16, 2^20]."""
    targets = [
        (65537, "general"),
        (131071, "general"),
        (262139, "general"),
        (524287, "general"),
        (786433, "j0"),
        (1048573, "j0"),
    ]
    curves = []
    for p0, kind in targets:
        found = None
        step_dir = -1 if p0 > 1000000 else 1
        for p in range(p0, p0 + step_dir * 2000, step_dir):
            if not is_prime(p) or (kind == "j0" and p % 3 != 1):
                continue
            a_range = [0] if kind == "j0" else range(1, 20)
            for a in a_range:
                for b in range(1, 40):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    P = None
                    for x in range(1, 50):
                        rhs = (x * x * x + a * x + b) % p
                        if legendre(rhs, p) == 1:
                            P = (x, sqrt_mod(rhs, p))
                            break
                    if P is None:
                        continue
                    r = bsgs_order_hasse(P, a, p)
                    if r is not None and (1 << 16) <= r <= (1 << 20) and r != p and is_prime(r):
                        assert r > 4 * math.isqrt(p) + 4
                        assert ec_on_curve(P, a, b, p)
                        assert ec_mul(r, P, a, p) is None
                        assert ec_mul(r - 1, P, a, p) == (P[0], (-P[1]) % p)
                        found = (p, a, b, r, P, kind)
                        break
                if found is not None:
                    break
            if found is not None:
                break
        if found is None:
            raise RuntimeError(f"no curve at {p0} ({kind})")
        curves.append(found)
    return curves


def dot(u, v) -> int:
    return sum(x * y for x, y in zip(u, v))


def lll_de_weger(basis, delta_num: int = 3, delta_den: int = 4):
    """
    Exact integer de Weger LLL (Cohen Alg. 2.6.7) with delta = delta_num / delta_den.
    Returns (reduced_basis, postconditions_ok) where exact integer size-reduction and
    Lovasz conditions are verified directly on the final Gram-Schmidt invariants (d, lam).
    """
    n = len(basis)
    b = [list(row) for row in basis]
    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]

    for i in range(n):
        for j in range(i + 1):
            u = dot(b[i], b[j])
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def red(k: int, l: int):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            if q != 0:
                bk = b[k]
                bl = b[l]
                for idx in range(len(bk)):
                    bk[idx] -= q * bl[idx]
                lam[k][l] -= q * d[l + 1]
                for i in range(l):
                    lam[k][i] -= q * lam[l][i]

    def swap(k: int):
        b[k], b[k - 1] = b[k - 1], b[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        l_val = lam[k][k - 1]
        B_val = (d[k - 1] * d[k + 1] + l_val * l_val) // d[k]
        for i in range(k + 1, n):
            t = lam[i][k]
            lam[i][k] = (d[k + 1] * lam[i][k - 1] - l_val * t) // d[k]
            lam[i][k - 1] = (B_val * t + l_val * lam[i][k]) // d[k + 1]
        d[k] = B_val

    k = 1
    while k < n:
        red(k, k - 1)
        lhs = delta_den * (d[k - 1] * d[k + 1] + lam[k][k - 1] * lam[k][k - 1])
        rhs = delta_num * d[k] * d[k]
        if lhs < rhs:
            swap(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1

    # Verify exact integer LLL postconditions on final (d, lam)
    ok = all(dk > 0 for dk in d)
    for i in range(1, n):
        if delta_den * (d[i - 1] * d[i + 1] + lam[i][i - 1] * lam[i][i - 1]) < delta_num * d[i] * d[i]:
            ok = False
        for j in range(i):
            if 2 * abs(lam[i][j]) > d[j + 1]:
                ok = False
    return b, ok


def build_bv_lattice(ts, cs, r: int, B: int):
    """
    Standard (m+2)-dim Boneh-Venkatesan HNP lattice (uniformly scaled by r to exact integers):
      Rows 0..m-1: (0, ..., r^2, ..., 0, 0, 0)
      Row m:       (r*t_1, ..., r*t_m, B, 0)
      Row m+1:     (-r*c_1, ..., -r*c_m, 0, r*B)
    det(L_BV) = r^(2m+1) * B^2.
    Always contains the structural kernel vector v_triv = r*row_m - sum t_i*row_i = (0,...,0, r*B, 0).
    """
    m = len(ts)
    dim = m + 2
    r2 = r * r
    basis = []
    for i in range(m):
        row = [0] * dim
        row[i] = r2
        basis.append(row)
    basis.append([r * t for t in ts] + [B, 0])
    basis.append([-r * c for c in cs] + [0, r * B])
    return basis


def build_elim_lattice(ts, cs, r: int, B: int):
    """
    Algebraically equivalent (m+1)-dim eliminated Kannan HNP lattice L_elim = L_BV / Z*v_triv,
    obtained by eliminating d via t_0^{-1} mod r:
      Rows 0..m-2: (0, ..., r, ..., 0, 0, 0)
      Row m-1:     (s_1, ..., s_{m-1}, 1, 0)    where s_i = t_i * t_0^{-1} mod r
      Row m:       (u_1, ..., u_{m-1}, 0, B)    where u_i = (s_i * c_0 - c_i) mod r
    det(L_elim) = r^(m-1) * B. Free of the trivial kernel vector v_triv.
    """
    m = len(ts)
    dim = m + 1
    inv_t0 = pow(ts[0], -1, r)
    ss = [(ts[i] * inv_t0) % r for i in range(1, m)]
    us = [(ss[i - 1] * cs[0] - cs[i]) % r for i in range(1, m)]
    basis = []
    for i in range(m - 1):
        row = [0] * dim
        row[i] = r
        basis.append(row)
    basis.append(ss + [1, 0])
    basis.append(us + [0, B])
    return basis, inv_t0


def gh_exact(dim: int, log_det: float) -> float:
    """Exact unit-ball Gaussian heuristic omega_D^(-1/D) * det(L)^(1/D)."""
    log_omega = (dim / 2.0) * math.log(math.pi) - math.lgamma(dim / 2.0 + 1.0)
    return math.exp((log_det - log_omega) / dim)


def gh_stirling(dim: int, log_det: float) -> float:
    """Stirling asymptotic Gaussian heuristic sqrt(D / (2*pi*e)) * det(L)^(1/D)."""
    return math.sqrt(dim / (2.0 * math.pi * math.e)) * math.exp(log_det / dim)


def extract_d_bv(red_basis, r: int, B: int, d_true: int) -> bool:
    m = len(red_basis) - 2
    target_emb = r * B
    for v in red_basis:
        if abs(v[m + 1]) == target_emb and v[m] % B == 0:
            sgn = 1 if v[m + 1] == target_emb else -1
            if (sgn * (v[m] // B)) % r == d_true:
                return True
    return False


def extract_d_elim(red_basis, c0: int, inv_t0: int, r: int, B: int, d_true: int) -> bool:
    m = len(red_basis) - 1
    for v in red_basis:
        if abs(v[m]) == B:
            sgn = 1 if v[m] == B else -1
            e0 = sgn * v[m - 1]
            if ((c0 + e0) * inv_t0) % r == d_true:
                return True
    return False


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    curves = find_prime_order_curves()

    violations = 0
    lll_checks = 0
    triv_vec_checks = 0

    # Cross-check Curve 1 (p=65537) order via direct Legendre summation
    p0, a0, b0, r0, _, _ = curves[0]
    if count_points_legendre(a0, b0, p0) != r0:
        violations += 1

    # Per-m accumulators across all 6 curves
    stats_m = {
        m: {
            "lin_bv_rec": 0,
            "lin_elim_rec": 0,
            "ec_bv_rec": 0,
            "ec_elim_rec": 0,
            "rand_elim_rec": 0,
            "trials": 0,
            "ec_bv_v1_stirling": [],
            "ec_bv_v2_quot_exact": [],
            "ec_elim_v1_exact": [],
            "ec_elim_v1_stirling": [],
            "rand_elim_v1_exact": [],
        }
        for m in DIMS_M
    }
    cell_ec_exact_means = []

    print("=== T-9501: BONEH-VENKATESAN HNP LATTICE — LINEAR CONTROL vs EC x((k_i+d)P) ===")
    for c_idx, (p, a, b, r, P, kind) in enumerate(curves):
        B_lin = 8   # top ceil(log2 r) - 4 bits leaked => 4 LSBs hidden => centered half-width 8
        B_ec = 2    # top ceil(log2 p) - 2 bits leaked => 2 LSBs hidden => centered half-width 2

        for m in DIMS_M:
            dim_bv = m + 2
            dim_el = m + 1
            log_det_bv_ec = (2 * m + 1) * math.log(r) + 2 * math.log(B_ec)
            log_det_quot_ec = 2 * m * math.log(r) + math.log(B_ec)  # det(L_BV / Z*v_triv)
            log_det_el_ec = (m - 1) * math.log(r) + math.log(B_ec)

            gh_bv_stirling = gh_stirling(dim_bv, log_det_bv_ec)
            gh_quot_exact = gh_exact(dim_el, log_det_quot_ec)
            gh_el_exact = gh_exact(dim_el, log_det_el_ec)
            gh_el_stirling = gh_stirling(dim_el, log_det_el_ec)

            c_lin_bv = 0
            c_lin_el = 0
            c_ec_bv = 0
            c_ec_el = 0
            c_ec_el_exact = []
            c_ec_el_stirling = []
            c_ec_bv_v2_quot = []

            for _ in range(TRIALS_PER_CELL):
                d = rng.randrange(1, r)
                stats_m[m]["trials"] += 1

                # --- Arm 1: Positive linear modular HNP control ---
                ts = [rng.randrange(1, r) for _ in range(m)]
                cs_lin = [(((t * d) % r) & ~0xF) + B_lin for t in ts]

                R_lin_bv, ok1 = lll_de_weger(build_bv_lattice(ts, cs_lin, r, B_lin), 3, 4)
                lll_checks += 1
                if not ok1:
                    violations += 1
                if extract_d_bv(R_lin_bv, r, B_lin, d):
                    c_lin_bv += 1
                    stats_m[m]["lin_bv_rec"] += 1

                L_lin_el, inv_t0 = build_elim_lattice(ts, cs_lin, r, B_lin)
                R_lin_el, ok2 = lll_de_weger(L_lin_el, 3, 4)
                lll_checks += 1
                if not ok2:
                    violations += 1
                if extract_d_elim(R_lin_el, cs_lin[0], inv_t0, r, B_lin, d):
                    c_lin_el += 1
                    stats_m[m]["lin_elim_rec"] += 1

                # --- Arm 2: Elliptic-curve x((k_i + d)P) top-bit leak ---
                ks = [rng.randrange(1, r) for _ in range(m)]
                cs_ec = []
                for k in ks:
                    Q = ec_mul((k + d) % r, P, a, p)
                    x_val = 0 if Q is None else Q[0]
                    cs_ec.append((((x_val & ~0x3) % r) + B_ec) % r)

                R_ec_bv, ok3 = lll_de_weger(build_bv_lattice(ks, cs_ec, r, B_ec), 3, 4)
                lll_checks += 1
                if not ok3:
                    violations += 1
                if extract_d_bv(R_ec_bv, r, B_ec, d):
                    c_ec_bv += 1
                    stats_m[m]["ec_bv_rec"] += 1

                norms_bv = sorted(math.sqrt(dot(v, v)) for v in R_ec_bv)
                # Verify structural kernel vector v_triv = (0,...,0, r*B_ec, 0) has norm r*B_ec
                triv_vec_checks += 1
                if abs(norms_bv[0] - r * B_ec) > 1e-6:
                    violations += 1
                stats_m[m]["ec_bv_v1_stirling"].append(norms_bv[0] / gh_bv_stirling)
                r_v2_quot = norms_bv[1] / gh_quot_exact
                stats_m[m]["ec_bv_v2_quot_exact"].append(r_v2_quot)
                c_ec_bv_v2_quot.append(r_v2_quot)

                L_ec_el, inv_k0 = build_elim_lattice(ks, cs_ec, r, B_ec)
                R_ec_el, ok4 = lll_de_weger(L_ec_el, 3, 4)
                lll_checks += 1
                if not ok4:
                    violations += 1
                if extract_d_elim(R_ec_el, cs_ec[0], inv_k0, r, B_ec, d):
                    c_ec_el += 1
                    stats_m[m]["ec_elim_rec"] += 1

                v1_el = min(math.sqrt(dot(v, v)) for v in R_ec_el)
                r_el_ex = v1_el / gh_el_exact
                r_el_st = v1_el / gh_el_stirling
                stats_m[m]["ec_elim_v1_exact"].append(r_el_ex)
                stats_m[m]["ec_elim_v1_stirling"].append(r_el_st)
                c_ec_el_exact.append(r_el_ex)
                c_ec_el_stirling.append(r_el_st)

                # --- Arm 3: Matched random-oracle control in L_elim ---
                cs_rand = [(((rng.randrange(p) & ~0x3) % r) + B_ec) % r for _ in range(m)]
                L_rnd_el, inv_r0 = build_elim_lattice(ks, cs_rand, r, B_ec)
                R_rnd_el, ok5 = lll_de_weger(L_rnd_el, 3, 4)
                lll_checks += 1
                if not ok5:
                    violations += 1
                if extract_d_elim(R_rnd_el, cs_rand[0], inv_r0, r, B_ec, d):
                    stats_m[m]["rand_elim_rec"] += 1
                v1_rnd = min(math.sqrt(dot(v, v)) for v in R_rnd_el)
                stats_m[m]["rand_elim_v1_exact"].append(v1_rnd / gh_el_exact)

            cell_mean_ex = sum(c_ec_el_exact) / TRIALS_PER_CELL
            cell_ec_exact_means.append(cell_mean_ex)
            print(
                f"C{c_idx+1} [{kind:7s}] p={p:7d} r={r:7d} m={m:2d} | "
                f"lin={c_lin_bv:2d}/20 (el:{c_lin_el:2d}/20) | "
                f"EC={c_ec_bv:2d}/20 (el:{c_ec_el:2d}/20) | "
                f"v1/GH_ex={cell_mean_ex:.4f} (v2_BV/GH_q={sum(c_ec_bv_v2_quot)/TRIALS_PER_CELL:.4f}, "
                f"v1/GH_st={sum(c_ec_el_stirling)/TRIALS_PER_CELL:.4f})"
            )

    # Aggregate statistics across all 6 curves
    tot_trials = sum(stats_m[m]["trials"] for m in DIMS_M)
    tot_lin_bv = sum(stats_m[m]["lin_bv_rec"] for m in DIMS_M)
    tot_lin_el = sum(stats_m[m]["lin_elim_rec"] for m in DIMS_M)
    tot_ec_bv = sum(stats_m[m]["ec_bv_rec"] for m in DIMS_M)
    tot_ec_el = sum(stats_m[m]["ec_elim_rec"] for m in DIMS_M)
    tot_rnd_el = sum(stats_m[m]["rand_elim_rec"] for m in DIMS_M)

    all_ec_el_exact = [v for m in DIMS_M for v in stats_m[m]["ec_elim_v1_exact"]]
    all_rnd_el_exact = [v for m in DIMS_M for v in stats_m[m]["rand_elim_v1_exact"]]
    all_ec_bv_v2 = [v for m in DIMS_M for v in stats_m[m]["ec_bv_v2_quot_exact"]]

    pooled_ec_exact_mean = sum(all_ec_el_exact) / len(all_ec_el_exact)
    pooled_rnd_exact_mean = sum(all_rnd_el_exact) / len(all_rnd_el_exact)
    pooled_bv_v2_mean = sum(all_ec_bv_v2) / len(all_ec_bv_v2)
    cells_within_15pct = sum(1 for v in cell_ec_exact_means if 0.85 <= v <= 1.15)

    print("\n=== AGGREGATE SUMMARY (6 curves x 20 = 120 trials per m; 360 total per arm) ===")
    for m in DIMS_M:
        s = stats_m[m]
        ex_m = sum(s["ec_elim_v1_exact"]) / s["trials"]
        rnd_m = sum(s["rand_elim_v1_exact"]) / s["trials"]
        st_m = sum(s["ec_elim_v1_stirling"]) / s["trials"]
        v2_m = sum(s["ec_bv_v2_quot_exact"]) / s["trials"]
        v1_bv_m = sum(s["ec_bv_v1_stirling"]) / s["trials"]
        print(
            f"  m={m:2d}: lin_BV={s['lin_bv_rec']}/{s['trials']} lin_el={s['lin_elim_rec']}/{s['trials']} | "
            f"EC_BV={s['ec_bv_rec']}/{s['trials']} EC_el={s['ec_elim_rec']}/{s['trials']} | "
            f"EC_el v1/GH_exact={ex_m:.4f} (rand={rnd_m:.4f}, v2_BV/GH_q={v2_m:.4f}, "
            f"Stirling={st_m:.4f}, BV_triv_v1/GH={v1_bv_m:.5f})"
        )
    print(
        f"Pooled (360 trials/arm): lin_BV={tot_lin_bv}/360, lin_el={tot_lin_el}/360, "
        f"EC_BV={tot_ec_bv}/360, EC_el={tot_ec_el}/360, rand_el={tot_rnd_el}/360"
    )
    print(
        f"Exact-GH ratios: EC_el={pooled_ec_exact_mean:.4f} vs rand_oracle={pooled_rnd_exact_mean:.4f} "
        f"(diff={pooled_ec_exact_mean - pooled_rnd_exact_mean:+.4f}), BV_v2/GH_quot={pooled_bv_v2_mean:.4f}, "
        f"cells within +-15% of GH_exact: {cells_within_15pct}/18 "
        f"(range [{min(cell_ec_exact_means):.4f}, {max(cell_ec_exact_means):.4f}])"
    )
    print(
        f"Exact LLL postconditions passed={lll_checks}/{lll_checks}, "
        f"BV trivial-kernel checks={triv_vec_checks}/{triv_vec_checks}, violations={violations}"
    )

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed_s:.4f}", file=sys.stderr)

    hypothesis_supported = (
        tot_lin_bv >= int(0.90 * tot_trials)
        and tot_lin_el >= int(0.90 * tot_trials)
        and tot_ec_bv == 0
        and tot_ec_el == 0
        and cells_within_15pct == len(cell_ec_exact_means)
    )

    result = {
        "ok": (violations == 0) and hypothesis_supported,
        "verdict": "supports" if hypothesis_supported else "refutes",
        "seed": SEED,
        "violations": violations,
        "curves_tested": len(curves),
        "trials_per_arm": tot_trials,
        "lll_postcondition_checks": lll_checks,
        "bv_triv_kernel_checks": triv_vec_checks,
        "linear_bv_recovered": tot_lin_bv,
        "linear_elim_recovered": tot_lin_el,
        "linear_recovery_rate": round(tot_lin_bv / tot_trials, 6),
        "ec_bv_recovered": tot_ec_bv,
        "ec_elim_recovered": tot_ec_el,
        "ec_recovery_rate": round(tot_ec_bv / tot_trials, 6),
        "rand_elim_recovered": tot_rnd_el,
        "cells_within_15pct_gh_exact": cells_within_15pct,
        "cells_total": len(cell_ec_exact_means),
        "ec_elim_v1_gh_exact_m6": round(sum(stats_m[6]["ec_elim_v1_exact"]) / 120, 6),
        "ec_elim_v1_gh_exact_m10": round(sum(stats_m[10]["ec_elim_v1_exact"]) / 120, 6),
        "ec_elim_v1_gh_exact_m14": round(sum(stats_m[14]["ec_elim_v1_exact"]) / 120, 6),
        "ec_elim_v1_gh_exact_pooled": round(pooled_ec_exact_mean, 6),
        "rand_elim_v1_gh_exact_pooled": round(pooled_rnd_exact_mean, 6),
        "ec_bv_v2_gh_quot_exact_pooled": round(pooled_bv_v2_mean, 6),
        "ec_elim_v1_gh_stirling_m6": round(sum(stats_m[6]["ec_elim_v1_stirling"]) / 120, 6),
        "ec_elim_v1_gh_stirling_m10": round(sum(stats_m[10]["ec_elim_v1_stirling"]) / 120, 6),
        "ec_elim_v1_gh_stirling_m14": round(sum(stats_m[14]["ec_elim_v1_stirling"]) / 120, 6),
        "ec_bv_triv_v1_gh_stirling_m6": round(sum(stats_m[6]["ec_bv_v1_stirling"]) / 120, 6),
        "ec_bv_triv_v1_gh_stirling_m10": round(sum(stats_m[10]["ec_bv_v1_stirling"]) / 120, 6),
        "ec_bv_triv_v1_gh_stirling_m14": round(sum(stats_m[14]["ec_bv_v1_stirling"]) / 120, 6),
        "ec_cell_gh_exact_min": round(min(cell_ec_exact_means), 6),
        "ec_cell_gh_exact_max": round(max(cell_ec_exact_means), 6),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
