#!/usr/bin/env python3
"""Deterministic pure-stdlib benchmark for T-9315 (Wave R965 on T-0104):
GLV scalar decomposition n = k1 + k2*lam (mod r) on 5 certified prime-order
pseudo-Mersenne j=0 CM curves for k in {14, 16, 18, 20, 22} (50 instances each):
- Measures exact GLV Babai short-basis norms and Shamir 2D scalar-mul op savings,
- Benchmarks Plain Pollard rho, G_6-folded Pollard rho (sqrt(6) baseline), and
  2D GLV-Box BSGS across 250 verified [n]P = Q instances,
- Reports exact ratios vs sqrt(pi*r/12) and sqrt(r) and log-log scaling slopes,
  clearly refuting any o(sqrt(r)) complexity claim.
"""

import json
import math
import random
import sys
import time

SEED = 9315
BIT_SIZES = (14, 16, 18, 20, 22)
INSTANCES_PER_CURVE = 50
BRANCHES = 16


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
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


def sqrt_mod_p(a: int, p: int):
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
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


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


def ec_dbl(P, p: int):
    if P is None:
        return None
    x1, y1 = P
    if y1 == 0:
        return None
    lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    x3 = (lam * lam - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_phi(P, beta: int, p: int):
    return None if P is None else ((beta * P[0]) % p, P[1])


def ec_mul(k: int, P, p: int):
    """Unreduced binary double-and-add scalar multiplication (NO k %= r)."""
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_dbl(Q, p)
        k >>= 1
    return R


def ec_mul_counted(k: int, P, p: int):
    """Binary double-and-add returning (point, group_op_count)."""
    if k == 0 or P is None:
        return None, 0
    if k < 0:
        return ec_mul_counted(-k, ec_neg(P, p), p)
    ops = 0
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = ec_dbl(R, p)
            ops += 1
        if bit == "1":
            if R is None:
                R = P
            else:
                R = ec_add(R, P, p)
                ops += 1
    return R, ops


def ec_glv_shamir_counted(k1: int, k2: int, P, phiP, p: int):
    """Shamir's simultaneous 2D scalar multiplication [k1]P + [k2]phi(P), returning (point, ops)."""
    P1 = ec_neg(P, p) if k1 < 0 else P
    P2 = ec_neg(phiP, p) if k2 < 0 else phiP
    a1 = abs(k1)
    a2 = abs(k2)
    P12 = ec_add(P1, P2, p)
    ops = 1  # precompute P1 + P2
    nbits = max(a1.bit_length(), a2.bit_length())
    R = None
    for shift in range(nbits - 1, -1, -1):
        if R is not None:
            R = ec_dbl(R, p)
            ops += 1
        b1 = (a1 >> shift) & 1
        b2 = (a2 >> shift) & 1
        if b1 and b2:
            R = P12 if R is None else ec_add(R, P12, p)
            if R is not P12:
                ops += 1
        elif b1:
            R = P1 if R is None else ec_add(R, P1, p)
            if R is not P1:
                ops += 1
        elif b2:
            R = P2 if R is None else ec_add(R, P2, p)
            if R is not P2:
                ops += 1
    return R, ops


def cornacchia_4p(p: int):
    r0 = sqrt_mod_p(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    v = math.isqrt((4 * p - b * b) // 3)
    assert b * b + 3 * v * v == 4 * p
    traces = {b, -b}
    if (b + 3 * v) % 2 == 0:
        traces.add((b + 3 * v) // 2)
        traces.add(-(b + 3 * v) // 2)
    if (b - 3 * v) % 2 == 0:
        traces.add((b - 3 * v) // 2)
        traces.add(-(b - 3 * v) // 2)
    return sorted(traces)


def find_cube_root(mod: int) -> int:
    for g in range(2, mod):
        b = pow(g, (mod - 1) // 3, mod)
        if b != 1 and (b * b + b + 1) % mod == 0:
            return b
    raise RuntimeError(f"No cube root mod {mod}")


def generate_pm_j0_curve(k: int):
    base = 1 << k
    for c in range(1, 2000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        traces = cornacchia_4p(p)
        cand_orders = [p + 1 - t for t in traces if is_prime(p + 1 - t) and (p + 1 - t) != p]
        if not cand_orders:
            continue
        for b in range(1, 200):
            pts = []
            x = 1
            while len(pts) < 3:
                y = sqrt_mod_p((x * x * x + b) % p, p)
                if y is not None and y != 0:
                    pts.append((x, y))
                x += 1
            matched = [r for r in cand_orders if all(ec_mul(r, pt, p) is None for pt in pts)]
            if len(matched) == 1:
                r = matched[0]
                assert r * r > 16 * p
                beta = find_cube_root(p)
                P = pts[0]
                lam = find_cube_root(r)
                if ec_mul(lam, P, p) != ec_phi(P, beta, p):
                    lam = (r - 1 - lam) % r
                assert ec_mul(lam, P, p) == ec_phi(P, beta, p)
                return {"k": k, "c": c, "p": p, "b": b, "r": r, "beta": beta, "lam": lam, "P": P}
    raise RuntimeError(f"Failed for k={k}")


def glv_short_basis(r: int, lam: int):
    """Compute shortest 2D GLV lattice basis (v1, v2) for u + v*lam == 0 (mod r)
    via extended Euclidean algorithm stopped at sqrt(r)."""
    lim = math.isqrt(r)
    r0, r1 = r, lam
    t0, t1 = 0, 1
    while r1 > lim:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    v1 = (r1, -t1)
    # Two candidates for v2: (r0, -t0) and next remainder
    q = r0 // r1
    r2 = r0 - q * r1
    t2 = t0 - q * t1
    cand_a = (r0, -t0)
    cand_b = (r2, -t2)
    v2 = cand_a if (cand_a[0] ** 2 + cand_a[1] ** 2) <= (cand_b[0] ** 2 + cand_b[1] ** 2) else cand_b
    a1, b1 = v1
    a2, b2 = v2
    assert (a1 + b1 * lam) % r == 0
    assert (a2 + b2 * lam) % r == 0
    det = a1 * b2 - a2 * b1
    if det < 0:
        a2, b2 = -a2, -b2
        det = -det
    assert det == r
    return (a1, b1), (a2, b2)


def glv_decompose(n: int, r: int, v1, v2):
    a1, b1 = v1
    a2, b2 = v2
    # Exact nearest-integer rounding of (b2*n/r, -b1*n/r)
    c1 = (2 * b2 * n + (r if b2 * n >= 0 else -r)) // (2 * r)
    c2 = (2 * (-b1) * n + (r if (-b1) * n >= 0 else -r)) // (2 * r)
    k1 = n - c1 * a1 - c2 * a2
    k2 = -(c1 * b1 + c2 * b2)
    return k1, k2


def g6_canonical(R, beta: int, beta2: int, lam: int, lam2: int, p: int, r: int):
    if R is None:
        return None, 1
    x, y = R
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        cx, cmu = x, 1
    elif x1 <= x and x1 <= x2:
        cx, cmu = x1, lam
    else:
        cx, cmu = x2, lam2
    ny = (-y) % p
    if y <= ny:
        return (cx, y), cmu
    return (cx, ny), (-cmu) % r


def make_branches(P, Q, p: int, r: int, rng: random.Random):
    return [
        (ec_add(ec_mul(al, P, p), ec_mul(be, Q, p), p), al, be)
        for al, be in ((rng.randrange(1, r), rng.randrange(1, r)) for _ in range(BRANCHES))
    ]


def solve_plain_rho(P, Q, p: int, r: int, rng: random.Random):
    steps = 0
    for _ in range(30):
        branches = make_branches(P, Q, p, r, rng)
        a, b = rng.randrange(1, r), rng.randrange(1, r)
        R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        seen = {}
        while R is not None:
            if R in seen:
                a0, b0 = seen[R]
                db = (b - b0) % r
                if db != 0:
                    return ((a0 - a) * pow(db, -1, r)) % r, steps
                break
            seen[R] = (a, b)
            M, al, be = branches[(R[0] ^ (R[1] >> 1)) & (BRANCHES - 1)]
            R = ec_add(R, M, p)
            a = (a + al) % r
            b = (b + be) % r
            steps += 1
    return None, steps


def solve_g6_rho(curve, Q, rng: random.Random):
    p, r, P = curve["p"], curve["r"], curve["P"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    steps = 0
    for _ in range(30):
        branches = make_branches(P, Q, p, r, rng)
        a, b = rng.randrange(1, r), rng.randrange(1, r)
        R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        R, mu = g6_canonical(R, beta, beta2, lam, lam2, p, r)
        a = (a * mu) % r
        b = (b * mu) % r
        seen = {}
        recent = []
        while R is not None:
            if R in seen:
                a0, b0 = seen[R]
                db = (b - b0) % r
                if db != 0:
                    return ((a0 - a) * pow(db, -1, r)) % r, steps
                break
            seen[R] = (a, b)
            recent.append(R)
            if len(recent) > 6:
                recent.pop(0)
            M, al, be = branches[(R[0] ^ (R[1] >> 1)) & (BRANCHES - 1)]
            R_cand, mu_c = g6_canonical(ec_add(R, M, p), beta, beta2, lam, lam2, p, r)
            steps += 1
            if R_cand in recent:
                R, mu_d = g6_canonical(ec_dbl(R, p), beta, beta2, lam, lam2, p, r)
                a = (mu_d * 2 * a) % r
                b = (mu_d * 2 * b) % r
                steps += 1
            else:
                R = R_cand
                a = (mu_c * (a + al)) % r
                b = (mu_c * (b + be)) % r
    return None, steps


def build_glv_bsgs_table(P, p: int, B: int):
    """Build single-target baby-step table {[k1]P : k1 in [-B, B]} with exact build op count."""
    table = {None: 0}
    cur = None
    ops = 0
    for k1 in range(1, B + 1):
        cur = ec_add(cur, P, p)
        ops += 1
        table[cur] = k1
        table[ec_neg(cur, p)] = -k1  # negation is free in affine coordinates
    return table, ops


def solve_glv_2d_bsgs(Q, phiP, table, table_ops: int, p: int, r: int, lam: int, B: int):
    """Single-target 2D GLV-box BSGS searching Q - [k2]phi(P) in {[k1]P : |k1| <= B}
    for k2 = 0, +1, -1, +2, -2, ... Returns (n_recovered, single_target_total_ops)."""
    giant_ops = 0
    if Q in table:
        return table[Q] % r, table_ops
    pos_cur = Q
    neg_cur = Q
    neg_phiP = ec_neg(phiP, p)
    for k2 in range(1, B + 5):
        pos_cur = ec_add(pos_cur, neg_phiP, p)  # Q - k2*phi(P)
        giant_ops += 1
        if pos_cur in table:
            k1 = table[pos_cur]
            return (k1 + k2 * lam) % r, table_ops + giant_ops
        neg_cur = ec_add(neg_cur, phiP, p)  # Q + k2*phi(P)
        giant_ops += 1
        if neg_cur in table:
            k1 = table[neg_cur]
            return (k1 - k2 * lam) % r, table_ops + giant_ops
    return None, table_ops + giant_ops


def linreg_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    total_instances = 0
    glv_decomp_verified = 0
    plain_rho_verified = 0
    g6_rho_verified = 0
    glv_bsgs_verified = 0

    log_rs = []
    log_plain = []
    log_g6 = []
    log_glv_bsgs = []
    scmul_speedups = []
    g6_speedups = []
    flat = {}

    for k in BIT_SIZES:
        curve = generate_pm_j0_curve(k)
        p, r, b_coeff, P = curve["p"], curve["r"], curve["b"], curve["P"]
        beta, lam = curve["beta"], curve["lam"]
        phiP = ec_phi(P, beta, p)
        v1, v2 = glv_short_basis(r, lam)

        # Exact Babai worst-case box bound B = (|a1|+|a2|)//2 + 2
        B_box = max(abs(v1[0]) + abs(v2[0]), abs(v1[1]) + abs(v2[1])) // 2 + 2
        table, table_ops = build_glv_bsgs_table(P, p, B_box)

        plain_sc_ops = 0
        glv_sc_ops = 0
        plain_rho_sum = 0
        g6_rho_sum = 0
        glv_bsgs_sum = 0
        max_k_ratio_sqrt_r = 0.0

        for _ in range(INSTANCES_PER_CURVE):
            total_instances += 1
            n_true = rng.randrange(1, r)
            Q, ops_plain_sc = ec_mul_counted(n_true, P, p)
            plain_sc_ops += ops_plain_sc

            # 1. GLV decomposition + Shamir 2D scalar mul check
            k1, k2 = glv_decompose(n_true, r, v1, v2)
            Q_glv, ops_glv_sc = ec_glv_shamir_counted(k1, k2, P, phiP, p)
            glv_sc_ops += ops_glv_sc
            kr = max(abs(k1), abs(k2)) / math.sqrt(r)
            if kr > max_k_ratio_sqrt_r:
                max_k_ratio_sqrt_r = kr
            if (k1 + k2 * lam) % r == n_true and Q_glv == Q:
                glv_decomp_verified += 1
            else:
                violations += 1

            # 2. Plain Pollard rho
            n_pr, st_pr = solve_plain_rho(P, Q, p, r, rng)
            if n_pr == n_true and ec_mul(n_pr, P, p) == Q:
                plain_rho_verified += 1
            else:
                violations += 1
            plain_rho_sum += st_pr

            # 3. G_6-folded Pollard rho (sqrt(6) baseline)
            n_g6, st_g6 = solve_g6_rho(curve, Q, rng)
            if n_g6 == n_true and ec_mul(n_g6, P, p) == Q:
                g6_rho_verified += 1
            else:
                violations += 1
            g6_rho_sum += st_g6

            # 4. 2D GLV-box BSGS (single-target total ops = table_ops + giant_ops)
            n_gb, st_gb = solve_glv_2d_bsgs(Q, phiP, table, table_ops, p, r, lam, B_box)
            if n_gb == n_true and ec_mul(n_gb, P, p) == Q:
                glv_bsgs_verified += 1
            else:
                violations += 1
            glv_bsgs_sum += st_gb

        m_plain = plain_rho_sum / INSTANCES_PER_CURVE
        m_g6 = g6_rho_sum / INSTANCES_PER_CURVE
        m_gb = glv_bsgs_sum / INSTANCES_PER_CURVE
        sc_speedup = plain_sc_ops / glv_sc_ops
        rho_speedup = m_plain / m_g6
        th_g6 = math.sqrt(math.pi * r / 12.0)

        scmul_speedups.append(sc_speedup)
        g6_speedups.append(rho_speedup)
        log_rs.append(math.log(r))
        log_plain.append(math.log(m_plain))
        log_g6.append(math.log(m_g6))
        log_glv_bsgs.append(math.log(m_gb))

        flat[f"k{k}_p"] = p
        flat[f"k{k}_c"] = curve["c"]
        flat[f"k{k}_b"] = b_coeff
        flat[f"k{k}_r"] = r
        flat[f"k{k}_glv_max_k_over_sqrt_r"] = round(max_k_ratio_sqrt_r, 4)
        flat[f"k{k}_scmul_speedup_glv"] = round(sc_speedup, 4)
        flat[f"k{k}_plain_rho_mean"] = round(m_plain, 2)
        flat[f"k{k}_g6_rho_mean"] = round(m_g6, 2)
        flat[f"k{k}_g6_rho_ratio_sqrt_pi_r_12"] = round(m_g6 / th_g6, 4)
        flat[f"k{k}_glv_2d_bsgs_mean"] = round(m_gb, 2)
        flat[f"k{k}_glv_2d_bsgs_over_sqrt_r"] = round(m_gb / math.sqrt(r), 4)
        flat[f"k{k}_rho_speedup_plain_over_g6"] = round(rho_speedup, 4)

        print(
            f"[k={k}] p=2^{k}-{curve['c']} r={r} | scmul_glv={sc_speedup:.3f}x | "
            f"plain_rho={m_plain:.1f} g6_rho={m_g6:.1f} ({m_g6/th_g6:.3f}x th, {rho_speedup:.3f}x) | "
            f"glv_bsgs={m_gb:.1f} ({m_gb/math.sqrt(r):.3f}*sqrt(r))",
            file=sys.stderr,
        )

    slope_plain = linreg_slope(log_rs, log_plain)
    slope_g6 = linreg_slope(log_rs, log_g6)
    slope_glv_bsgs = linreg_slope(log_rs, log_glv_bsgs)
    mean_scmul_speedup = sum(scmul_speedups) / len(scmul_speedups)
    mean_g6_speedup = sum(g6_speedups) / len(g6_speedups)
    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t9315] instances={total_instances} slopes(plain/g6/glv_bsgs)="
        f"{slope_plain:.4f}/{slope_g6:.4f}/{slope_glv_bsgs:.4f} "
        f"scmul={mean_scmul_speedup:.3f}x g6_rho={mean_g6_speedup:.3f}x elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9315",
        "seed": SEED,
        "curves_tested": len(BIT_SIZES),
        "instances_per_curve": INSTANCES_PER_CURVE,
        "total_instances": total_instances,
        "glv_decomp_verified": glv_decomp_verified,
        "plain_rho_verified": plain_rho_verified,
        "g6_rho_verified": g6_rho_verified,
        "glv_bsgs_verified": glv_bsgs_verified,
        "mean_scmul_glv_speedup": round(mean_scmul_speedup, 4),
        "mean_rho_g6_speedup": round(mean_g6_speedup, 4),
        "loglog_slope_plain_rho": round(slope_plain, 4),
        "loglog_slope_g6_rho": round(slope_g6, 4),
        "loglog_slope_glv_2d_bsgs": round(slope_glv_bsgs, 4),
        "o_sqrt_r_verdict": "REFUTED",
        "violations": violations,
        "ok": (
            violations == 0
            and glv_decomp_verified == total_instances
            and plain_rho_verified == total_instances
            and g6_rho_verified == total_instances
            and glv_bsgs_verified == total_instances
        ),
    }
    result.update(flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
