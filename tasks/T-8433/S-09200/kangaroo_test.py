#!/usr/bin/env python3
"""Empirical tame-and-wild Pollard kangaroo test on a 40-bit prime-order curve.

Pure Python standard library only. Deterministic seeds; all curve constants inline.
Two explicit 32-entry jump-table families with exact arithmetic mean mu and gcd 1:
  (1) "spread32": 32 integers in a broad window around mu (primary test of the
      jump-mean hypothesis, avoiding modular lattice resonance).
  (2) "pow2_32": 32 power-of-two entries with repetitions (the literal wording
      "32 power-of-two jump steps" is impossible for distinct powers because
      (2^32-1)/32 is far larger than sqrt(W)/2; repetitions keep mean = mu).
The 40-bit curve has prime field p and prime group order r.
"""
import json
import math
import random
import time

# Inline 40-bit prime-order curve E: y^2 = x^3 + 0*x + 2 over F_p
P_MOD = 1099511626771    # 2^40 - 1005, prime
A_CURVE = 0
B_CURVE = 2
R_ORDER = 1099510182553   # prime; point G has order r; Hasse interval pins #E = r
GX = 4
GY = 1034432963889
G = (GX, GY)


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    p = P_MOD
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A_CURVE) % p
        lam = lam * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p
        lam = lam * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return R


def is_probable_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def spread32_steps(mu):
    """32 integers around mu with mean exactly mu and gcd 1.

    Multipliers are (31-d)/31 and (31+d)/31 for d=1..16, giving a broad
    well-mixed jump set occupying roughly [0.48*mu, 1.52*mu].
    """
    mult = [31 - d for d in range(16, 0, -1)] + [31 + d for d in range(1, 17)]
    steps = [max(1, int(round(mu * m / 31.0))) for m in mult]
    # Correct tiny rounding drift to keep the exact target mean when possible.
    diff = 32 * mu - sum(steps)
    i = 0
    while diff != 0:
        idx = i % 32
        delta = 1 if diff > 0 else -1
        if steps[idx] + delta >= 1:
            steps[idx] += delta
            diff -= delta
        i += 1
    g = 0
    for s in steps:
        g = math.gcd(g, s)
    if g != 1:
        steps[0] += 1
        steps[-1] -= 1
        g2 = 0
        for s in steps:
            g2 = math.gcd(g2, s)
        # No further nudge should be needed for these mu values.
        assert g2 == 1
    return sorted(steps)


def pow2_32_steps(mu):
    """32 power-of-two entries, gcd 1, exact mean mu (mu a power of 2).

    One 1, fifteen 2*mu steps, and sixteen powers of two obtained by splitting
    the binary expansion of 2*mu-1 so that they sum to 2*mu-1:
    total = 1 + 15*(2*mu) + (2*mu-1) = 32*mu.
    """
    assert mu > 1 and mu & (mu - 1) == 0
    e = mu.bit_length() - 1
    small = [1 << i for i in range(e + 1)]
    while len(small) < 16:
        idx = max(range(len(small)), key=lambda i: small[i])
        v = small.pop(idx)
        assert v > 1
        small.extend((v // 2, v // 2))
    steps = sorted([1] + [2 * mu] * 15 + small)
    assert len(steps) == 32 and sum(steps) == 32 * mu
    g = 0
    for s in steps:
        g = math.gcd(g, s)
    assert g == 1
    return steps


def build_jump_points(steps):
    points = {}
    for s in set(steps):
        points[s] = ec_mul(s, G)
    return [points[s] for s in steps]


def is_dp(pt, mask):
    return (pt[0] & mask) == 0


def kangaroo_trial(W, steps, jump_pts, d, k):
    """One tame-and-wild trial for k in [0, W-1]; tame starts at scalar W.

    Returns (total_steps, solved, verified, hit_cap).
    """
    cap = 12 * math.isqrt(W)
    Q = ec_mul(k, G)
    tame = ec_mul(W, G)
    wild = Q
    st = 0
    sw = 0
    total = 0
    table = {}
    mask = (1 << d) - 1

    # Initial points may themselves be distinguished points.
    if is_dp(tame, mask):
        table[tame] = (0, 0)
    if is_dp(wild, mask):
        if wild in table:
            tag, sw0 = table[wild]
            cand = (W + 0 - sw0) % R_ORDER
            if cand < W and ec_mul(cand, G) == Q:
                return total, True, cand == k, False
        else:
            table[wild] = (1, 0)

    verification_ok = True
    while total < cap:
        # Tame step
        idx = tame[0] & 31
        tame = ec_add(tame, jump_pts[idx])
        st += steps[idx]
        total += 1
        if is_dp(tame, mask):
            ent = table.get(tame)
            if ent is None:
                table[tame] = (0, st)
            elif ent[0] == 1:
                # W + st = k + sw  =>  k = W + st - sw
                cand = (W + st - ent[1]) % R_ORDER
                if cand < W and ec_mul(cand, G) == Q:
                    return total, True, (cand == k) and verification_ok, False
                verification_ok = False
        if total >= cap:
            break
        # Wild step
        idx = wild[0] & 31
        wild = ec_add(wild, jump_pts[idx])
        sw += steps[idx]
        total += 1
        if is_dp(wild, mask):
            ent = table.get(wild)
            if ent is None:
                table[wild] = (1, sw)
            elif ent[0] == 0:
                # W + st_stored = k + sw  =>  k = W + st_stored - sw
                cand = (W + ent[1] - sw) % R_ORDER
                if cand < W and ec_mul(cand, G) == Q:
                    return total, True, (cand == k) and verification_ok, False
                verification_ok = False
    return total, False, verification_ok, True


def run_setting(W, mu, table_fn, d, trials=40, seed_base=0):
    steps = table_fn(mu)
    jump_pts = build_jump_points(steps)
    sqrtW = math.isqrt(W)
    rng = random.Random(seed_base)
    total_steps = 0
    solved_steps = []
    solved = 0
    verified = 0
    cap_hits = 0
    t0 = time.time()
    for _ in range(trials):
        k = rng.randrange(W)
        S, ok, ver, capped = kangaroo_trial(W, steps, jump_pts, d, k)
        total_steps += S
        if ok:
            solved += 1
            solved_steps.append(S)
            if ver:
                verified += 1
        if capped:
            cap_hits += 1
    return {
        "mu": mu,
        "table_mean": round(sum(steps) / 32.0, 4),
        "table_min": min(steps),
        "table_max": max(steps),
        "trial_mean_S_over_sqrtW": round(total_steps / trials / sqrtW, 4),
        "trial_mean_solved_S_over_sqrtW": (
            round(sum(solved_steps) / len(solved_steps) / sqrtW, 4) if solved_steps else None),
        "success_rate": round(solved / trials, 4),
        "verified_fraction_of_solved": round(verified / solved, 4) if solved else None,
        "solved": solved,
        "failures": trials - solved,
        "cap_hits": cap_hits,
        "seconds": round(time.time() - t0, 2),
    }


def main():
    t_start = time.time()
    assert is_probable_prime(P_MOD) and is_probable_prime(R_ORDER)
    lhs = (GY * GY) % P_MOD
    rhs = (pow(GX, 3, P_MOD) + A_CURVE * GX + B_CURVE) % P_MOD
    assert lhs == rhs
    assert ec_mul(R_ORDER, G) is None

    widths = [2 ** 16, 2 ** 18, 2 ** 20]
    specs = [
        ("under_4x_small", lambda b: 2 ** (b - 3)),  # sqrt(W)/8
        ("optimal", lambda b: 2 ** (b - 1)),         # sqrt(W)/2
        ("over_4x_large", lambda b: 2 ** (b + 1)),   # 2*sqrt(W)
    ]
    families = [
        ("pow2_32", pow2_32_steps, 80),
        ("spread32", spread32_steps, 40),
    ]
    out = {
        "ok": True,
        "curve": {"p": P_MOD, "a": A_CURVE, "b": B_CURVE, "r": R_ORDER, "G": [GX, GY]},
        "trials_per_setting": {"pow2_32": 80, "spread32": 40},
        "cap_factor": 12,
        "families": {},
    }

    for fam_name, table_fn, trials in families:
        fam_out = {}
        for W in widths:
            b = (W.bit_length() - 1) // 2
            d = max(1, b - 5)  # DP probability 2^-d ~ 32/sqrt(W)
            settings = {}
            for si, (name, mul_fn) in enumerate(specs):
                mu = mul_fn(b)
                seed = 0xEC0D2026 + W * 131 + si * 17
                settings[name] = run_setting(W, mu, table_fn, d, trials, seed)
            opt_all = settings["optimal"]["trial_mean_S_over_sqrtW"]
            opt_sol = settings["optimal"]["trial_mean_solved_S_over_sqrtW"]
            for name in ("under_4x_small", "over_4x_large"):
                settings[name]["penalty_vs_optimal_all"] = round(
                    settings[name]["trial_mean_S_over_sqrtW"] / opt_all, 4)
                if settings[name]["trial_mean_solved_S_over_sqrtW"] and opt_sol:
                    settings[name]["penalty_vs_optimal_solved"] = round(
                        settings[name]["trial_mean_solved_S_over_sqrtW"] / opt_sol, 4)
            fam_out[str(W)] = {"sqrt_W": 1 << b, "d_bits": d, "settings": settings}
        out["families"][fam_name] = fam_out

    out["elapsed_s"] = round(time.time() - t_start, 2)
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
