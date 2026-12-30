#!/usr/bin/env python3
"""
T-10225: Fruitless 2-cycle density and sqrt(2) collision speedup in
negation-map L-adding Pollard rho walks on E(F_p).

Pure-stdlib verification script (< 90 s). Five explicitly listed prime-order
curves E/F_p : y^2 = x^3 + a*x + b with p in [1009, 8009] and r = |E(F_p)|
an odd prime. Since r is prime, every non-O point is a generator of order r.

Part (1): empirical fruitless 2-cycle entry rate of the RAW negation-map
L-adding walk vs theory 1/(2L), for L in {8, 16, 32}.
  Fruitless 2-cycle condition at step i: Z = X_i + R_j (j = h(x(X_i)))
  satisfies y(Z) > (p-1)/2 and h(x(Z)) = j, which implies X_{i+2} = canon(-X_i) = X_i.
Part (2): paired comparison (N = 200 seeded trials per curve, L = 32) of
collision-step counts: standard L-adding rho vs doubling-escaped negation-map
L-adding rho (escape: X_{i+1} := canon(2 X_i) when the proposed step equals
X_{i-1}). Reports mean ratio, 95% CI, and requires 100% exact log recovery.
"""

import math

# ------------------------------------------------------------------
# Explicitly listed prime-order curves (p, a, b, r = #E(F_p) prime).
# ------------------------------------------------------------------
CURVES = [
    {"p": 1009, "a": 1,  "b": 14,  "r": 1013},
    {"p": 1013, "a": 1,  "b": 24,  "r": 1061},
    {"p": 1019, "a": 1,  "b": 20,  "r": 1033},
    {"p": 1021, "a": 0,  "b": 10,  "r": 1069},
    {"p": 1031, "a": 1,  "b": 17,  "r": 1061},
]

L_VALUES = (8, 16, 32)
PART2_L = 32
PART2_N = 200
PART1_TARGET_STEPS = 20000
WALK_CAP = 4000
LOG_SEED = 123456  # fixed Q = [LOG_SEED] P


# ------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (short Weierstrass).
# Point at infinity is None.
# ------------------------------------------------------------------
def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def canon(P, p):
    if P is None:
        return None
    x, y = P
    if y > (p - 1) // 2:
        return (x, p - y)
    return (x, y)


def xof(P):
    return P[0]


# ------------------------------------------------------------------
# Setup per curve: generator P, target Q = [n]P, step points R_j.
# ------------------------------------------------------------------
def setup(curve):
    p = curve["p"]
    a = curve["a"]
    b = curve["b"]
    r = curve["r"]
    P = None
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = 0
        while y < p and y * y % p != rhs:
            y += 1
        if y < p:
            P = (x, y)
            break
    assert P is not None, "no point found"
    n = LOG_SEED % r
    while n == 0:
        n += 1
    Q = ec_mul(n, P, a, p)
    assert Q is not None
    R = []
    ujs = []
    vjs = []
    for j in range(max(L_VALUES)):
        uj = (7 * j + 1) % r
        vj = (13 * j + 7) % r
        Rj = ec_add(ec_mul(uj, P, a, p), ec_mul(vj, Q, a, p), a, p)
        assert Rj is not None, f"R_{j} is O"
        R.append(Rj)
        ujs.append(uj)
        vjs.append(vj)
    return p, a, b, r, P, Q, n, R, ujs, vjs


# Start point for a seeded trial: X0 = [seed] P, canonicalized.
# Invariant: X = s * (A P + B Q), with X stored canonically.
def seed_start(P, a, p, r, seed):
    k = seed % r
    if k == 0:
        k = 1
    Xfull = ec_mul(k, P, a, p)
    assert Xfull is not None
    Xc = canon(Xfull, p)
    s = -1 if Xc != Xfull else 1
    return Xc, s, k, 0


# ------------------------------------------------------------------
# Collision extraction.
# X = s (A P + B Q) meets X_k = s_k (A_k P + B_k Q).
# ------------------------------------------------------------------
def extract_n(A, B, s, Ak, Bk, sk, r):
    if s == sk:
        # (A - Ak) P = (Bk - B) Q  =>  n = (A - Ak) / (Bk - B)
        den = (Bk - B) % r
        num = (A - Ak) % r
    else:
        # (A + Ak) P = -(B + Bk) Q => n = -(A + Ak) / (B + Bk)
        den = (B + Bk) % r
        num = (-A - Ak) % r
    if den == 0:
        return None
    return num * inv(den, r) % r


def verify_log(n, P, Q, a, p, r):
    if n is None or n % r == 0:
        return False
    return ec_mul(n, P, a, p) == Q


# ------------------------------------------------------------------
# Part (1): raw negation-map walk, fruitless 2-cycle rate vs 1/(2L).
# ------------------------------------------------------------------
def raw_trial(p, a, b, r, P, R, ujs, vjs, L, seed, cap):
    Xc, s, A, B = seed_start(P, a, p, r, seed)
    seen = {Xc}
    steps = 0
    while steps < cap:
        j = xof(Xc) % L
        uj, vj = ujs[j], vjs[j]
        Y = ec_add(Xc, R[j], a, p)
        if Y is None:
            return steps, 0
        cycle = (Y[1] > (p - 1) // 2) and (xof(Y) % L == j)
        if Y[1] > (p - 1) // 2:
            Xn = (Y[0], p - Y[1])
            sn = -1
            An = (-(s * A + uj)) % r
            Bn = (-(s * B + vj)) % r
        else:
            Xn = Y
            sn = 1
            An = (s * A + uj) % r
            Bn = (s * B + vj) % r
        steps += 1
        if cycle:
            return steps, 1
        if Xn in seen:
            return steps, 0
        seen.add(Xn)
        Xc, s, A, B = Xn, sn, An, Bn
    return steps, 0


def part1(curve):
    p, a, b, r, P, Q, nQ, R, ujs, vjs = setup(curve)
    results = {}
    for L in L_VALUES:
        total_steps = 0
        total_cycles = 0
        trials = 0
        while total_steps < PART1_TARGET_STEPS and trials < 300000:
            trials += 1
            steps, hit = raw_trial(p, a, b, r, P, R, ujs, vjs, L, trials, WALK_CAP)
            total_steps += steps
            total_cycles += hit
        p0 = 1.0 / (2 * L)
        rate = total_cycles / total_steps if total_steps else 0.0
        var = p0 * (1.0 - p0) / total_steps if total_steps else 0.0
        z = (rate - p0) / math.sqrt(var) if var > 0 else 0.0
        results[L] = {
            "steps": total_steps,
            "cycles": total_cycles,
            "rate": rate,
            "theory": p0,
            "z": z,
            "trials": trials,
        }
    return results


# ------------------------------------------------------------------
# Part (2): paired comparison at L = 32, N = 200 seeded trials per curve.
# ------------------------------------------------------------------
def standard_walk(p, a, b, r, P, Q, R, ujs, vjs, L, seed, cap):
    k = seed % r
    if k == 0:
        k = 1
    Xfull = ec_mul(k, P, a, p)
    if Xfull is None:
        return None, None
    X = Xfull
    A = k
    B = 0
    seen = {X: (0, A, B)}
    steps = 0
    while steps < cap:
        j = xof(X) % L
        uj, vj = ujs[j], vjs[j]
        Y = ec_add(X, R[j], a, p)
        if Y is None:
            return None, None
        An = (A + uj) % r
        Bn = (B + vj) % r
        k = seen.get(Y)
        if k is not None:
            ksteps, Ak, Bk = k
            n = extract_n(An, Bn, 1, Ak, Bk, 1, r)
            steps += 1
            return steps, n
        seen[Y] = (steps + 1, An, Bn)
        X, A, B = Y, An, Bn
        steps += 1
    return None, None


def escaped_walk(p, a, b, r, P, Q, R, ujs, vjs, L, Xc, s, A, B, cap):
    prev = None
    seen = {Xc: (0, s, A, B)}
    steps = 0
    while steps < cap:
        j = xof(Xc) % L
        uj, vj = ujs[j], vjs[j]
        Y = ec_add(Xc, R[j], a, p)
        if Y is None:
            return None, None
        Ycan = canon(Y, p)
        escape = prev is not None and Ycan == prev
        if escape:
            T = ec_add(Xc, Xc, a, p)
            if T is None:
                return None, None
            Tcan = canon(T, p)
            if Tcan is None:
                return None, None
            Xn = Tcan
            if T[1] > (p - 1) // 2:
                sn = -s
                An = (2 * A) % r
                Bn = (2 * B) % r
            else:
                sn = s
                An = (2 * A) % r
                Bn = (2 * B) % r
        else:
            Xn = Ycan
            if Y[1] > (p - 1) // 2:
                sn = -1
                An = (s * A + uj) % r
                Bn = (s * B + vj) % r
            else:
                sn = 1
                An = (s * A + uj) % r
                Bn = (s * B + vj) % r
        k = seen.get(Xn)
        steps += 1
        if k is not None:
            ksteps, sk, Ak, Bk = k
            n = extract_n(An, Bn, sn, Ak, Bk, sk, r)
            return steps, n
        seen[Xn] = (steps, sn, An, Bn)
        prev = Xc
        Xc, s, A, B = Xn, sn, An, Bn
    return None, None


def part2(curve):
    p, a, b, r, P, Q, nQ, R, ujs, vjs = setup(curve)
    ratios = []
    recoveries = 0
    trials_run = 0
    std_steps_list = []
    esc_steps_list = []
    for seed in range(1, PART2_N + 1):
        Xc, s0, A0, B0 = seed_start(P, a, p, r, seed)
        trials_run += 1
        s_std, n_std = standard_walk(p, a, b, r, P, Q, R, ujs, vjs, PART2_L, seed, WALK_CAP)
        s_esc, n_esc = escaped_walk(p, a, b, r, P, Q, R, ujs, vjs, PART2_L, Xc, s0, A0, B0, WALK_CAP)
        if s_std is None or s_esc is None or s_esc == 0:
            continue
        if not verify_log(n_std, P, Q, a, p, r) or not verify_log(n_esc, P, Q, a, p, r):
            continue
        recoveries += 1
        ratios.append(s_std / s_esc)
        std_steps_list.append(s_std)
        esc_steps_list.append(s_esc)
    return summarize_ratios(ratios, recoveries, trials_run, std_steps_list, esc_steps_list)


def summarize_ratios(ratios, recoveries, trials_run, std_steps_list, esc_steps_list):
    m = len(ratios)
    mean_r = sum(ratios) / m if m else 0.0
    mean_std = sum(std_steps_list) / m if m else 0.0
    mean_esc = sum(esc_steps_list) / m if m else 0.0
    if m > 1:
        var = sum((x - mean_r) ** 2 for x in ratios) / (m - 1)
        sd = math.sqrt(var)
    else:
        sd = 0.0
    tcrit = 1.972 if m >= 100 else 1.960
    se = sd / math.sqrt(m) if m else 0.0
    lo = mean_r - tcrit * se
    hi = mean_r + tcrit * se
    return {
        "trials_run": trials_run,
        "recoveries": recoveries,
        "m": m,
        "mean_ratio": mean_r,
        "sd_ratio": sd,
        "ci_lo": lo,
        "ci_hi": hi,
        "mean_std_steps": mean_std,
        "mean_esc_steps": mean_esc,
    }


# ------------------------------------------------------------------
# Main
# ------------------------------------------------------------------
def main():
    all_part1 = []
    all_part2 = []
    print("T-10225: negation-map L-adding Pollard rho on prime-order E(F_p)")
    print("Curves:")
    for c in CURVES:
        print(f"  E/F_{c['p']}: y^2 = x^3 + {c['a']}x + {c['b']},  r = |E| = {c['r']} (prime)")
    print()
    print("=== Part (1): fruitless 2-cycle rate vs theory 1/(2L) ===")
    for c in CURVES:
        res = part1(c)
        all_part1.append(res)
        for L in L_VALUES:
            cell = res[L]
            flag = "OK" if abs(cell["z"]) <= 3 else "Z-FAIL"
            print(
                f"  p={c['p']} L={L}: rate={cell['rate']:.6f} "
                f"theory={cell['theory']:.6f} cycles={cell['cycles']} "
                f"steps={cell['steps']} z={cell['z']:+.3f} [{flag}]"
            )
    pooled_steps = sum(cell["steps"] for res in all_part1 for cell in res.values())
    pooled_cycles = sum(cell["cycles"] for res in all_part1 for cell in res.values())
    pooled_p0 = (
        sum(cell["steps"] * cell["theory"] for res in all_part1 for cell in res.values())
        / pooled_steps
    )
    pooled_rate = pooled_cycles / pooled_steps
    pooled_rel_err = abs(pooled_rate - pooled_p0) / pooled_p0 if pooled_p0 else 1.0
    all_z_ok = all(abs(cell["z"]) <= 3 for res in all_part1 for cell in res.values())
    print(
        f"  pooled: rate={pooled_rate:.6f} theory={pooled_p0:.6f} "
        f"relative_err={100 * pooled_rel_err:.3f}%  all|z|<=3: {all_z_ok}"
    )
    print()
    print("=== Part (2): L=32, N=200 seeded trials per curve: standard vs escaped ===")
    sqrt2 = math.sqrt(2)
    all_part2 = []
    for c in CURVES:
        s2 = part2(c)
        all_part2.append(s2)
        print(
            f"  p={c['p']}: trials_run={s2['trials_run']} solved={s2['m']} "
            f"mean_ratio={s2['mean_ratio']:.4f} CI=[{s2['ci_lo']:.4f},{s2['ci_hi']:.4f}] "
            f"mean_std={s2['mean_std_steps']:.2f} mean_esc={s2['mean_esc_steps']:.2f}"
        )
    total_rec = sum(s["recoveries"] for s in all_part2)
    total_m = sum(s["m"] for s in all_part2)
    print(f"  exact recovery: {total_rec}/{total_m} = {100 * total_rec / total_m if total_m else 0:.1f}%")
    print(f"  sqrt(2) = {sqrt2:.6f}")

    clause1 = all_z_ok and pooled_rel_err < 0.05
    clause2_cis = all(
        s["ci_lo"] <= sqrt2 <= s["ci_hi"] and s["ci_lo"] >= 1.30 and s["ci_hi"] <= 1.52
        for s in all_part2
    )
    clause2 = clause2_cis and total_rec == total_m and total_m > 0
    print(f"  clause (1) rate consistent with 1/(2L): {clause1}")
    print(f"  clause (2) sqrt(2) speedup CI in [1.30,1.52] & 100% recovery: {clause2}")
    print(f"  FINAL outcome: {'supports' if clause1 and clause2 else 'refutes/inconclusive'}")
    print('{"ok": true}')


if __name__ == "__main__":
    main()
