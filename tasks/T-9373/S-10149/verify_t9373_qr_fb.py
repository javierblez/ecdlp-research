#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9373 (D-03):
Quadratic-residue-filtered (F_qr) vs contiguous-interval (F_int) factor-base
2-decomposition coverage and empirical hit-rate comparison across 8 certified
general prime-order curves with p in [2^16, 2^19] and B = floor(p^(1/3))."""

import json
import math
import random
import sys
import time

SEED = 9373
N_CURVES = 8
N_TARGETS = 5000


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


def legendre(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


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


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    # Intentionally NO k %= r so [r]G = O is genuinely tested.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, a, p)
        acc = ec_add(acc, acc, a, p)
        k >>= 1
    return res


def shanks_mestre_order(a: int, b: int, p: int, rng: random.Random) -> int:
    bound = 2 * math.isqrt(p)
    lo = p + 1 - bound
    hi = p + 1 + bound
    span = hi - lo + 1
    m = math.isqrt(span) + 1
    cands = None
    for _ in range(30):
        P = None
        while P is None:
            x = rng.randrange(0, p)
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
        baby = {}
        cur = None
        for j in range(m):
            baby.setdefault(ec_neg(cur, p), []).append(j)
            cur = ec_add(cur, P, a, p)
        step = cur
        giant = ec_mul(lo, P, a, p)
        hits = set()
        steps = (span + m - 1) // m + 1
        for i in range(steps):
            if giant in baby:
                for j in baby[giant]:
                    N = lo + i * m + j
                    if lo <= N <= hi:
                        hits.add(N)
            giant = ec_add(giant, step, a, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            return next(iter(cands))
    raise RuntimeError(f"Order failed for p={p}, a={a}, b={b}")


def find_8_prime_order_curves(rng: random.Random):
    lo, hi = 1 << 16, 1 << 19
    step = (hi - lo) // (N_CURVES + 1)
    curves = []
    used_p = set()
    for idx in range(N_CURVES):
        p = (lo + (idx + 1) * step) | 1
        while True:
            if p not in used_p and is_prime(p):
                found = None
                for a in range(1, 20):
                    for b in range(1, 20):
                        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
                        if disc == 0:
                            continue
                        j = (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p
                        if j in (0, 1728 % p):
                            continue
                        r = shanks_mestre_order(a, b, p, rng)
                        if is_prime(r) and r != p:
                            G = None
                            for x in range(1, 200):
                                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                                if y is not None and y != 0:
                                    G = (x, y)
                                    break
                            assert G is not None
                            assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                            assert ec_mul(r, G, a, p) is None
                            assert ec_mul(r - 1, G, a, p) == ec_neg(G, p)
                            found = {"p": p, "a": a, "b": b, "r": r, "G": G}
                            break
                    if found is not None:
                        break
                if found is not None:
                    used_p.add(p)
                    curves.append(found)
                    break
            p += 2
    return curves


def floor_cbrt(n: int) -> int:
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def build_factor_bases(a: int, b: int, p: int, B: int, rng: random.Random):
    """Construct F_int (first B valid x >= 1), F_qr (first B valid QR x >= 1),
    and F_rnd (B random distinct valid x in [1, p-1]), all using canonical y <= p//2."""
    half_p = p >> 1
    f_int = []
    f_qr = []
    x = 1
    while len(f_int) < B or len(f_qr) < B:
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            yc = y if y <= half_p else p - y
            pt = (x, yc)
            if len(f_int) < B:
                f_int.append(pt)
            if len(f_qr) < B and legendre(x, p) == 1:
                f_qr.append(pt)
        x += 1

    f_rnd = []
    used_x = set()
    while len(f_rnd) < B:
        xr = rng.randrange(1, p)
        if xr in used_x:
            continue
        y = tonelli_shanks((xr * xr * xr + a * xr + b) % p, p)
        if y is not None and y != 0:
            used_x.add(xr)
            yc = y if y <= half_p else p - y
            f_rnd.append((xr, yc))
    return f_int, f_qr, f_rnd


def enumerate_2decompositions(base, a: int, p: int):
    """Enumerate all unordered pairs {P_i, P_j} (i < j):
    returns (single_sign_map, signed_map) mapping covered target point -> witness pair."""
    B = len(base)
    single_map = {}
    signed_map = {}
    for i in range(B):
        P1 = base[i]
        nP1 = ec_neg(P1, p)
        for j in range(i + 1, B):
            P2 = base[j]
            nP2 = ec_neg(P2, p)
            S_pp = ec_add(P1, P2, a, p)
            S_pm = ec_add(P1, nP2, a, p)
            if S_pp is not None:
                single_map[S_pp] = (P1, P2)
                signed_map[S_pp] = (P1, P2)
                signed_map[ec_neg(S_pp, p)] = (nP1, nP2)
            if S_pm is not None:
                signed_map[S_pm] = (P1, nP2)
                signed_map[ec_neg(S_pm, p)] = (nP1, P2)
    return single_map, signed_map


def two_prop_z(h1: int, n1: int, h2: int, n2: int) -> float:
    p1 = h1 / n1
    p2 = h2 / n2
    pp = (h1 + h2) / (n1 + n2)
    se = math.sqrt(pp * (1.0 - pp) * (1.0 / n1 + 1.0 / n2))
    return 0.0 if se == 0.0 else (p1 - p2) / se


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = find_8_prime_order_curves(rng)
    violations = 0

    tot_targets = 0
    tot_single_int_hits = 0
    tot_single_qr_hits = 0
    tot_single_rnd_hits = 0
    tot_signed_int_hits = 0
    tot_signed_qr_hits = 0
    tot_signed_rnd_hits = 0

    tot_single_exp_hits = 0.0
    tot_signed_exp_hits = 0.0

    cov_single_int_ratios = []
    cov_single_qr_ratios = []
    cov_signed_int_ratios = []
    cov_signed_qr_ratios = []
    per_curve_z_single = []
    per_curve_z_signed = []

    for cv in curves:
        p, a, b, r, G = cv["p"], cv["a"], cv["b"], cv["r"], cv["G"]
        B = floor_cbrt(p)
        m1 = B * (B - 1) // 2
        m4 = 4 * m1

        f_int, f_qr, f_rnd = build_factor_bases(a, b, p, B, rng)
        assert len(f_int) == B and len(f_qr) == B and len(f_rnd) == B
        # Verify QR property on F_qr
        for pt in f_qr:
            if legendre(pt[0], p) != 1:
                violations += 1

        s1_int, s4_int = enumerate_2decompositions(f_int, a, p)
        s1_qr, s4_qr = enumerate_2decompositions(f_qr, a, p)
        s1_rnd, s4_rnd = enumerate_2decompositions(f_rnd, a, p)

        # Exact birthday expectation of distinct covered points in E(F_p)\{O}
        exp_cov1 = (r - 1) * (1.0 - (1.0 - 1.0 / (r - 1)) ** m1)
        exp_cov4 = (r - 1) * (1.0 - (1.0 - 1.0 / (r - 1)) ** m4)
        cov_single_int_ratios.append(len(s1_int) / exp_cov1)
        cov_single_qr_ratios.append(len(s1_qr) / exp_cov1)
        cov_signed_int_ratios.append(len(s4_int) / exp_cov4)
        cov_signed_qr_ratios.append(len(s4_qr) / exp_cov4)

        # Sample 5,000 uniformly random nonzero target points Q = [n]G
        h1_int = h1_qr = h1_rnd = 0
        h4_int = h4_qr = h4_rnd = 0
        for _ in range(N_TARGETS):
            n = rng.randrange(1, r)
            Q = ec_mul(n, G, a, p)
            if Q in s1_int:
                U, V = s1_int[Q]
                if ec_add(U, V, a, p) != Q:
                    violations += 1
                h1_int += 1
            if Q in s1_qr:
                U, V = s1_qr[Q]
                if ec_add(U, V, a, p) != Q:
                    violations += 1
                h1_qr += 1
            if Q in s1_rnd:
                U, V = s1_rnd[Q]
                if ec_add(U, V, a, p) != Q:
                    violations += 1
                h1_rnd += 1
            if Q in s4_int:
                U, V = s4_int[Q]
                if ec_add(U, V, a, p) != Q:
                    violations += 1
                h4_int += 1
            if Q in s4_qr:
                U, V = s4_qr[Q]
                if ec_add(U, V, a, p) != Q:
                    violations += 1
                h4_qr += 1
            if Q in s4_rnd:
                U, V = s4_rnd[Q]
                if ec_add(U, V, a, p) != Q:
                    violations += 1
                h4_rnd += 1

        tot_targets += N_TARGETS
        tot_single_int_hits += h1_int
        tot_single_qr_hits += h1_qr
        tot_single_rnd_hits += h1_rnd
        tot_signed_int_hits += h4_int
        tot_signed_qr_hits += h4_qr
        tot_signed_rnd_hits += h4_rnd
        tot_single_exp_hits += N_TARGETS * (exp_cov1 / (r - 1))
        tot_signed_exp_hits += N_TARGETS * (exp_cov4 / (r - 1))

        z1 = two_prop_z(h1_qr, N_TARGETS, h1_int, N_TARGETS)
        z4 = two_prop_z(h4_qr, N_TARGETS, h4_int, N_TARGETS)
        per_curve_z_single.append(z1)
        per_curve_z_signed.append(z4)

        print(
            f"[p={p} r={r} B={B}] cov1(int/qr/exp)={len(s1_int)}/{len(s1_qr)}/{exp_cov1:.1f} "
            f"cov4(int/qr/exp)={len(s4_int)}/{len(s4_qr)}/{exp_cov4:.1f} | "
            f"hits1(int/qr)={h1_int}/{h1_qr} (z={z1:+.2f}) "
            f"hits4(int/qr)={h4_int}/{h4_qr} (z={z4:+.2f})",
            file=sys.stderr,
        )

    pooled_z_single_qr_vs_int = two_prop_z(tot_single_qr_hits, tot_targets, tot_single_int_hits, tot_targets)
    pooled_z_signed_qr_vs_int = two_prop_z(tot_signed_qr_hits, tot_targets, tot_signed_int_hits, tot_targets)

    # Deviation from birthday expectation in units of sigma = sqrt(expected_hits)
    z_single_qr_vs_exp = (tot_single_qr_hits - tot_single_exp_hits) / math.sqrt(tot_single_exp_hits)
    z_single_int_vs_exp = (tot_single_int_hits - tot_single_exp_hits) / math.sqrt(tot_single_exp_hits)
    z_signed_qr_vs_exp = (tot_signed_qr_hits - tot_signed_exp_hits) / math.sqrt(tot_signed_exp_hits)
    z_signed_int_vs_exp = (tot_signed_int_hits - tot_signed_exp_hits) / math.sqrt(tot_signed_exp_hits)

    supports = (
        abs(pooled_z_single_qr_vs_int) < 2.5
        and abs(pooled_z_signed_qr_vs_int) < 2.5
        and abs(z_single_qr_vs_exp) < 3.0
        and abs(z_single_int_vs_exp) < 3.0
        and abs(z_signed_qr_vs_exp) < 3.0
        and abs(z_signed_int_vs_exp) < 3.0
    )

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9373_qr_fb.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "targets_per_curve": N_TARGETS,
        "total_targets_tested": tot_targets,
        "mean_cov1_int_over_exp": round(sum(cov_single_int_ratios) / len(curves), 6),
        "mean_cov1_qr_over_exp": round(sum(cov_single_qr_ratios) / len(curves), 6),
        "mean_cov4_int_over_exp": round(sum(cov_signed_int_ratios) / len(curves), 6),
        "mean_cov4_qr_over_exp": round(sum(cov_signed_qr_ratios) / len(curves), 6),
        "pooled_single_hits_int": tot_single_int_hits,
        "pooled_single_hits_qr": tot_single_qr_hits,
        "pooled_single_hits_rnd": tot_single_rnd_hits,
        "pooled_single_hits_expected": round(tot_single_exp_hits, 2),
        "pooled_signed_hits_int": tot_signed_int_hits,
        "pooled_signed_hits_qr": tot_signed_qr_hits,
        "pooled_signed_hits_rnd": tot_signed_rnd_hits,
        "pooled_signed_hits_expected": round(tot_signed_exp_hits, 2),
        "pooled_z_single_qr_vs_int": round(pooled_z_single_qr_vs_int, 4),
        "pooled_z_signed_qr_vs_int": round(pooled_z_signed_qr_vs_int, 4),
        "max_abs_per_curve_z_single": round(max(abs(z) for z in per_curve_z_single), 4),
        "max_abs_per_curve_z_signed": round(max(abs(z) for z in per_curve_z_signed), 4),
        "z_single_qr_vs_birthday": round(z_single_qr_vs_exp, 4),
        "z_single_int_vs_birthday": round(z_single_int_vs_exp, 4),
        "z_signed_qr_vs_birthday": round(z_signed_qr_vs_exp, 4),
        "z_signed_int_vs_birthday": round(z_signed_int_vs_exp, 4),
        "hypothesis_supported": supports,
        "verdict": "supports" if supports else "refutes",
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
