#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9327 (closing Wave R966 3/3 on T-0104):
Empirical scaling measurement across k in {16, 20, 24, 28} on certified prime-order
pseudo-Mersenne j=0 CM curves E_b/F_p : y^2 = x^3 + b (p = 2^k - c = 1 mod 3),
running 100 uniform instances per bit size (800 total real solves) of van Oorschot-Wiener
Distinguished-Point Pollard rho (Teske-32 adding walk) both Plain and with phi+Crandall
G_6 quotient folding + window-6 fruitless-cycle doubling escape."""

import json
import math
import random
import sys
import time

SEED = 9327
N_INSTANCES = 100
K_LIST = (16, 20, 24, 28)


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


def find_cube_root_unity(p: int) -> int:
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError(f"No cube root mod {p}")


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
    # Intentionally NO k %= r so [r]G = O and [n]G = Q are genuinely checked.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, p)
        acc = ec_add(acc, acc, p)
        k >>= 1
    return res


def crandall_reduce(val: int, k: int, c: int, mask: int, p: int) -> int:
    """Exact Crandall modular folding for p = 2^k - c on 0 <= val < p^2."""
    t = (val & mask) + c * (val >> k)
    t = (t & mask) + c * (t >> k)
    if t >= p:
        t -= p
    if t >= p:
        t -= p
    return t


def find_certified_pm_j0_curve(k: int):
    base = 1 << k
    mask = base - 1
    for c in range(1, 5000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        if c * c + 2 * c > base:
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
        prime_orders = [r for r in cand_orders if is_prime(r) and r != p and r % 6 == 1]
        if not prime_orders:
            continue
        for b in range(1, 64):
            P = None
            for x in range(1, 200):
                rhs = (x * x * x + b) % p
                y = tonelli_shanks(rhs, p)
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
                beta = find_cube_root_unity(p)
                lam0 = find_cube_root_unity(r)
                phi_P = ((beta * P[0]) % p, P[1])
                if ec_mul(lam0, P, p) == phi_P:
                    lam = lam0
                else:
                    lam = (r - 1 - lam0) % r
                    assert ec_mul(lam, P, p) == phi_P
                return {
                    "k": k,
                    "c": c,
                    "mask": mask,
                    "p": p,
                    "b": b,
                    "r": r,
                    "G": P,
                    "beta": beta,
                    "beta2": (beta * beta) % p,
                    "lam": lam,
                    "lam2": (lam * lam) % r,
                }
    raise RuntimeError(f"No certified PM j=0 curve for k={k}")


def build_teske_table(G, Q, r: int, p: int, rng: random.Random):
    """Build 32-branch Teske adding walk table M_j = [u_j]G + [v_j]Q."""
    table = []
    for _ in range(32):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        M = ec_add(ec_mul(u, G, p), ec_mul(v, Q, p), p)
        while M is None:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            M = ec_add(ec_mul(u, G, p), ec_mul(v, Q, p), p)
        table.append((M[0], M[1], u, v))
    return table


def rho_plain_dp(G, Q, r: int, p: int, k: int, rng: random.Random):
    """Distinguished-Point Pollard rho (Teske-32 adding walk) WITHOUT phi/Crandall."""
    table = build_teske_table(G, Q, r, p, rng)
    # Identical DP density for Plain and phi+Crandall: dp_bits in {2, 4, 6, 8} for k in {16, 20, 24, 28}
    dp_bits = max(2, (k // 2) - 6)
    dp_mask = (1 << dp_bits) - 1
    max_trail = 20 << dp_bits
    dp_table = {}
    ops = 0

    while True:
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = ec_add(ec_mul(a, G, p), ec_mul(b, Q, p), p)
        if X is None:
            continue
        x, y = X
        for _ in range(max_trail):
            mx, my, u, v = table[x & 31]
            ops += 1
            if x == mx:
                if (y + my) % p == 0:
                    break
                s = (3 * x * x * pow((2 * y) % p, -1, p)) % p
            else:
                s = ((my - y) * pow((mx - x) % p, -1, p)) % p
            nx = (s * s - x - mx) % p
            y = (s * (x - nx) - y) % p
            x = nx
            a = (a + u) % r
            b = (b + v) % r

            if ((x >> 5) & dp_mask) == 0:
                key = (x, y)
                prev = dp_table.get(key)
                if prev is not None:
                    a0, b0 = prev
                    db = (b0 - b) % r
                    if db != 0:
                        n = ((a - a0) * pow(db, -1, r)) % r
                        return n, ops
                    break
                dp_table[key] = (a, b)
                break


def rho_phi_crandall_dp(cv: dict, Q, rng: random.Random):
    """Distinguished-Point Pollard rho on G_6 = <-1, phi> quotient using Crandall
    modular folding (p = 2^k - c), beta-invariant x^3-indexed Teske-32 walk,
    and window-6 fruitless-cycle doubling escape."""
    k = cv["k"]
    c = cv["c"]
    mask = cv["mask"]
    p = cv["p"]
    half_p = p >> 1
    r = cv["r"]
    G = cv["G"]
    beta = cv["beta"]
    beta2 = cv["beta2"]
    lam = cv["lam"]
    lam2 = cv["lam2"]
    neg_one = r - 1
    neg_lam = r - lam
    neg_lam2 = r - lam2

    table = build_teske_table(G, Q, r, p, rng)
    dp_bits = max(2, (k // 2) - 6)
    dp_mask = (1 << dp_bits) - 1
    max_trail = 20 << dp_bits
    dp_table = {}
    ops = 0

    def canonicalize(x: int, y: int, a: int, b: int):
        v1 = beta * x
        x1 = (v1 & mask) + c * (v1 >> k)
        x1 = (x1 & mask) + c * (x1 >> k)
        if x1 >= p:
            x1 -= p
        if x1 >= p:
            x1 -= p

        v2 = beta2 * x
        x2 = (v2 & mask) + c * (v2 >> k)
        x2 = (x2 & mask) + c * (x2 >> k)
        if x2 >= p:
            x2 -= p
        if x2 >= p:
            x2 -= p

        if x <= x1 and x <= x2:
            cx = x
            u = 1
        elif x1 <= x2:
            cx = x1
            u = lam
        else:
            cx = x2
            u = lam2

        if y > half_p:
            cy = p - y
            if u == 1:
                u = neg_one
            elif u == lam:
                u = neg_lam
            else:
                u = neg_lam2
        else:
            cy = y

        if u == 1:
            return cx, cy, a, b
        if u == neg_one:
            return cx, cy, (r - a) % r, (r - b) % r
        return cx, cy, (a * u) % r, (b * u) % r

    while True:
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = ec_add(ec_mul(a, G, p), ec_mul(b, Q, p), p)
        if X is None:
            continue
        x, y, a, b = canonicalize(X[0], X[1], a, b)
        recent = [-1, -1, -1, -1, -1, -1]
        rpos = 0

        for _ in range(max_trail):
            # Crandall-folded x^3 mod p (strictly invariant on all 6 G_6 orbit elements)
            t2 = x * x
            x2_cr = (t2 & mask) + c * (t2 >> k)
            x2_cr = (x2_cr & mask) + c * (x2_cr >> k)
            if x2_cr >= p:
                x2_cr -= p
            if x2_cr >= p:
                x2_cr -= p
            t3 = x2_cr * x
            x3_cr = (t3 & mask) + c * (t3 >> k)
            x3_cr = (x3_cr & mask) + c * (x3_cr >> k)
            if x3_cr >= p:
                x3_cr -= p
            if x3_cr >= p:
                x3_cr -= p

            recent[rpos] = x
            rpos = (rpos + 1) % 6

            mx, my, u, v = table[x3_cr & 31]
            ops += 1
            if x == mx:
                if (y + my) % p == 0:
                    break
                s = (3 * x2_cr * pow((2 * y) % p, -1, p)) % p
            else:
                s = ((my - y) * pow((mx - x) % p, -1, p)) % p
            s2 = s * s
            s2_cr = (s2 & mask) + c * (s2 >> k)
            s2_cr = (s2_cr & mask) + c * (s2_cr >> k)
            if s2_cr >= p:
                s2_cr -= p
            if s2_cr >= p:
                s2_cr -= p
            nx = (s2_cr - x - mx) % p
            ny = (s * (x - nx) - y) % p
            na = (a + u) % r
            nb = (b + v) % r
            cx, cy, ca, cb = canonicalize(nx, ny, na, nb)

            # Window-6 fruitless-cycle escape: if cx already in last 6 steps, double instead
            if cx in recent:
                ops += 1
                if y == 0:
                    break
                sd = (3 * x2_cr * pow((2 * y) % p, -1, p)) % p
                sd2 = sd * sd
                sd2_cr = (sd2 & mask) + c * (sd2 >> k)
                sd2_cr = (sd2_cr & mask) + c * (sd2_cr >> k)
                if sd2_cr >= p:
                    sd2_cr -= p
                if sd2_cr >= p:
                    sd2_cr -= p
                dx = (sd2_cr - x - x) % p
                dy = (sd * (x - dx) - y) % p
                cx, cy, ca, cb = canonicalize(dx, dy, (a + a) % r, (b + b) % r)

            x, y, a, b = cx, cy, ca, cb

            # Check distinguished point on new canonical state using Crandall-folded x^3
            nt2 = x * x
            nx2_cr = (nt2 & mask) + c * (nt2 >> k)
            nx2_cr = (nx2_cr & mask) + c * (nx2_cr >> k)
            if nx2_cr >= p:
                nx2_cr -= p
            if nx2_cr >= p:
                nx2_cr -= p
            nt3 = nx2_cr * x
            nx3_cr = (nt3 & mask) + c * (nt3 >> k)
            nx3_cr = (nx3_cr & mask) + c * (nx3_cr >> k)
            if nx3_cr >= p:
                nx3_cr -= p
            if nx3_cr >= p:
                nx3_cr -= p

            if ((nx3_cr >> 5) & dp_mask) == 0:
                key = (x, y)
                prev = dp_table.get(key)
                if prev is not None:
                    a0, b0 = prev
                    db = (b0 - b) % r
                    if db != 0:
                        n = ((a - a0) * pow(db, -1, r)) % r
                        return n, ops
                    break
                dp_table[key] = (a, b)
                break


def ols_fit(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    r2 = (sxy * sxy) / (sxx * syy) if syy > 0 else 1.0
    return slope, r2


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    violations = 0
    ks = []
    log2_rs = []
    log2_plain = []
    log2_phi_cr = []
    per_k = {}

    for k in K_LIST:
        cv = find_certified_pm_j0_curve(k)
        p, c, mask, r, G = cv["p"], cv["c"], cv["mask"], cv["r"], cv["G"]

        # Verify Crandall folding exactness on 200 random products
        for _ in range(200):
            u = rng.randrange(0, p)
            v = rng.randrange(0, p)
            if crandall_reduce(u * v, k, c, mask, p) != (u * v) % p:
                violations += 1

        plain_ops = []
        phi_cr_ops = []
        for _ in range(N_INSTANCES):
            n = rng.randrange(1, r)
            Q = ec_mul(n, G, p)

            n1, ops1 = rho_plain_dp(G, Q, r, p, k, rng)
            if n1 != n or ec_mul(n1, G, p) != Q:
                violations += 1
            plain_ops.append(ops1)

            n2, ops2 = rho_phi_crandall_dp(cv, Q, rng)
            if n2 != n or ec_mul(n2, G, p) != Q:
                violations += 1
            phi_cr_ops.append(ops2)

        mean_plain = sum(plain_ops) / len(plain_ops)
        mean_phi_cr = sum(phi_cr_ops) / len(phi_cr_ops)
        speedup = mean_plain / mean_phi_cr

        ks.append(float(k))
        log2_rs.append(math.log2(r))
        log2_plain.append(math.log2(mean_plain))
        log2_phi_cr.append(math.log2(mean_phi_cr))

        per_k[k] = {
            "p": p,
            "c": c,
            "b": cv["b"],
            "r": r,
            "mean_plain_ops": round(mean_plain, 2),
            "mean_phi_crandall_ops": round(mean_phi_cr, 2),
            "speedup": round(speedup, 4),
            "plain_over_sqrt_r": round(mean_plain / math.sqrt(r), 4),
            "phi_cr_over_sqrt_r": round(mean_phi_cr / math.sqrt(r), 4),
        }
        print(
            f"[k={k}] p=2^{k}-{c}={p} r={r} plain={mean_plain:.1f} "
            f"phi+cr={mean_phi_cr:.1f} speedup={speedup:.4f}x",
            file=sys.stderr,
        )

    slope_k_plain, r2_k_plain = ols_fit(ks, log2_plain)
    slope_k_phi, r2_k_phi = ols_fit(ks, log2_phi_cr)
    slope_r_plain, r2_r_plain = ols_fit(log2_rs, log2_plain)
    slope_r_phi, r2_r_phi = ols_fit(log2_rs, log2_phi_cr)
    mean_speedup = sum(per_k[k]["speedup"] for k in K_LIST) / len(K_LIST)

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9327_scaling.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "instances_per_k": N_INSTANCES,
        "total_solves_verified": 2 * N_INSTANCES * len(K_LIST),
        "p_k16": per_k[16]["p"],
        "r_k16": per_k[16]["r"],
        "mean_plain_ops_k16": per_k[16]["mean_plain_ops"],
        "mean_phi_crandall_ops_k16": per_k[16]["mean_phi_crandall_ops"],
        "speedup_k16": per_k[16]["speedup"],
        "p_k20": per_k[20]["p"],
        "r_k20": per_k[20]["r"],
        "mean_plain_ops_k20": per_k[20]["mean_plain_ops"],
        "mean_phi_crandall_ops_k20": per_k[20]["mean_phi_crandall_ops"],
        "speedup_k20": per_k[20]["speedup"],
        "p_k24": per_k[24]["p"],
        "r_k24": per_k[24]["r"],
        "mean_plain_ops_k24": per_k[24]["mean_plain_ops"],
        "mean_phi_crandall_ops_k24": per_k[24]["mean_phi_crandall_ops"],
        "speedup_k24": per_k[24]["speedup"],
        "p_k28": per_k[28]["p"],
        "r_k28": per_k[28]["r"],
        "mean_plain_ops_k28": per_k[28]["mean_plain_ops"],
        "mean_phi_crandall_ops_k28": per_k[28]["mean_phi_crandall_ops"],
        "speedup_k28": per_k[28]["speedup"],
        "mean_speedup_across_k": round(mean_speedup, 4),
        "sqrt6_baseline": round(math.sqrt(6.0), 4),
        "slope_log2ops_vs_k_plain": round(slope_k_plain, 4),
        "r2_log2ops_vs_k_plain": round(r2_k_plain, 6),
        "slope_log2ops_vs_k_phi_crandall": round(slope_k_phi, 4),
        "r2_log2ops_vs_k_phi_crandall": round(r2_k_phi, 6),
        "slope_logops_vs_logr_plain": round(slope_r_plain, 4),
        "slope_logops_vs_logr_phi_crandall": round(slope_r_phi, 4),
        "sub_sqrt_r_refuted": slope_r_phi > 0.45 and mean_speedup < 3.0,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
