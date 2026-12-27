#!/usr/bin/env python3
r"""
T-9757 (D-08): p-adic carry digit distribution and lag-1 autocorrelation of
single-step Hensel-lift additions Lift(kP) + Lift(P) in E~(Z/p^2 Z) along full
scalar orbits on 4 non-anomalous prime-order curves E/F_p.

Pure Python standard library, deterministic (SEED = 20261227), strictly
unreduced scalar arithmetic (no k %= r), exact verification of every lift and
every Z/p^2 addition, shuffle-null baseline and positive control, flat
timing-free ECDLP_RESULT_JSON. (No o(sqrt(r)) general ECDLP claim.)
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 20261227
SHUFFLES = 200
CHI2_CRIT = 27.877  # chi-square, df = 9, p = 0.001

CURVES = [
    ("E1", 4001, 1, 27, 4019),
    ("E2", 8009, 1, 77, 7919),
    ("E3", 12007, 1, 28, 12043),
    ("E4", 16001, 1, 26, 15859),
]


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


def sqrt_mod(a: int, p: int):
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
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def count_and_generator(p: int, a: int, b: int):
    """Exact Legendre point count and minimal-x / minimal-y generator candidate."""
    cnt = 1
    half = (p - 1) // 2
    gen = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
            if gen is None:
                gen = (x, 0)
        elif pow(rhs, half, p) == 1:
            cnt += 2
            if gen is None:
                y = sqrt_mod(rhs, p)
                if y > half:
                    y = p - y
                gen = (x, y)
    return cnt, gen


def ec_add_p(P, Q, a: int, p: int):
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_p(R, Q, a, p)
        Q = ec_add_p(Q, Q, a, p)
        k >>= 1
    return R


def hensel_lift(x: int, y: int, a: int, b: int, p: int):
    """Minimal Hensel lift (x, y + t*p) in E~(Z/p^2): y~^2 = x^3 + a x + b mod p^2."""
    p2 = p * p
    f = (x * x * x + a * x + b) % p2
    diff = (f - y * y) % p2
    assert diff % p == 0
    t = ((diff // p) * pow((2 * y) % p, -1, p)) % p
    yt = (y + t * p) % p2
    assert (yt * yt - f) % p2 == 0
    return (x, yt)


def chord_add_p2(P, Q, a: int, p2: int):
    """Affine addition in E~(Z/p^2); denominators are units mod p by construction."""
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 == y2:
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p2, -1, p2)) % p2
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p2, -1, p2)) % p2
    x3 = (lam * lam - x1 - x2) % p2
    y3 = (lam * (x1 - x3) - y1) % p2
    return (x3, y3)


def pearson(u, v):
    n = len(u)
    mu = sum(u) / n
    mv = sum(v) / n
    su = sum((x - mu) ** 2 for x in u)
    sv = sum((y - mv) ** 2 for y in v)
    if su == 0 or sv == 0:
        return 0.0
    return sum((x - mu) * (y - mv) for x, y in zip(u, v)) / math.sqrt(su * sv)


def chi2_10bin(c, p: int):
    """10-bin chi-square of floor(10*c/p). Returns (exact-mass expectation, equal 1/10 expectation)."""
    n = len(c)
    obs = [0] * 10
    for v in c:
        obs[(10 * v) // p] += 1
    masses = [0] * 10
    for v in range(p):
        masses[(10 * v) // p] += 1
    chi_exact = sum((o - n * m / p) ** 2 / (n * m / p) for o, m in zip(obs, masses))
    chi_equal = sum((o - n / 10.0) ** 2 / (n / 10.0) for o in obs)
    return chi_exact, chi_equal, obs


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    total_steps = 0
    mod_checks = 0
    curve_p2_checks = 0
    lift_checks = 0
    curves_pass = 0
    curves_pass_equal = 0
    controls_hit = 0

    result = {"seed": SEED, "shuffles": SHUFFLES, "curves_tested": len(CURVES)}
    print("=== T-9757: p-adic carry digits of Lift(kP) + Lift(P) in E~(Z/p^2) ===")

    for cname, p, a, b, r in CURVES:
        p2 = p * p
        disc = (4 * a ** 3 + 27 * b * b) % p
        cnt, G = count_and_generator(p, a, b)
        if not (is_prime(p) and is_prime(r) and r != p and disc != 0 and cnt == r):
            violations += 1
            raise RuntimeError(f"curve certification failed on {cname}: count={cnt}")
        if ec_mul_unreduced(r, G, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, G, a, p) != (G[0], (-G[1]) % p):
            violations += 1

        # Orbit kP for k = 1..r-1 (index k-1), full y in [0, p-1] representative
        pts = []
        cur = G
        for _ in range(1, r):
            pts.append(cur)
            cur = ec_add_p(cur, G, a, p)
        if cur is not None:
            violations += 1
        xs = [pt[0] for pt in pts]
        liftP = hensel_lift(G[0], G[1], a, b, p)
        lift_checks += 1

        carries = []
        for k in range(1, r - 1):  # k = 1..r-2
            Pk = pts[k - 1]
            if k >= 2 and Pk[0] == G[0]:
                violations += 1
            Lk = hensel_lift(Pk[0], Pk[1], a, b, p)
            lift_checks += 1
            S = chord_add_p2(Lk, liftP, a, p2)
            total_steps += 1
            x_next = pts[k][0]  # x((k+1)P)
            if S[0] % p != x_next:
                violations += 1
            mod_checks += 1
            f = (S[0] * S[0] * S[0] + a * S[0] + b) % p2
            if (S[1] * S[1] - f) % p2 != 0:
                violations += 1
            curve_p2_checks += 1
            delta = S[0] - x_next
            if delta % p != 0:
                violations += 1
            carries.append((delta // p) % p)

        n = len(carries)  # r - 2
        rho1 = pearson(carries[:-1], carries[1:])
        z1 = rho1 * math.sqrt(r - 3)
        chi_exact, chi_equal, obs = chi2_10bin(carries, p)
        passed = (abs(z1) >= 3.0) or (chi_exact >= CHI2_CRIT)
        passed_equal = (abs(z1) >= 3.0) or (chi_equal >= CHI2_CRIT)
        curves_pass += 1 if passed else 0
        curves_pass_equal += 1 if passed_equal else 0

        # Shuffle-null baseline (same multiset of carry digits, random order)
        null_abs_z = []
        null_chi = []
        work = list(carries)
        for _ in range(SHUFFLES):
            rng.shuffle(work)
            null_abs_z.append(abs(pearson(work[:-1], work[1:]) * math.sqrt(r - 3)))
        emp_p_z = (1 + sum(1 for v in null_abs_z if v >= abs(z1))) / (SHUFFLES + 1)

        # Distribution diagnostics
        distinct = len(set(carries))
        mean_c = statistics.mean(carries)
        sd_c = statistics.pstdev(carries)
        carry_corr_x = pearson(carries, [xs[k] for k in range(1, r - 1)])
        carry_corr_k = pearson(carries, list(range(1, r - 1)))

        # Positive control: deliberately biased sequence must be flagged by chi-square
        biased = [v // 2 for v in carries]
        chi_b, _, _ = chi2_10bin(biased, p)
        ctrl_hit = chi_b >= CHI2_CRIT
        controls_hit += 1 if ctrl_hit else 0

        print(
            f"{cname} p={p} r={r} P=({G[0]},{G[1]}) n={n}: rho1={rho1:+.6f} z1={z1:+.4f} | "
            f"chi2(exact)={chi_exact:.3f} chi2(equal)={chi_equal:.3f} | shuffle emp_p(z)={emp_p_z:.4f} | "
            f"distinct={distinct} mean={mean_c:.1f}/{(p-1)/2:.1f} sd={sd_c:.1f}/{p/math.sqrt(12):.1f} | "
            f"corr(c,x)={carry_corr_x:+.4f} corr(c,k)={carry_corr_k:+.4f} | biased-ctrl chi2={chi_b:.1f} hit={ctrl_hit} | pass={passed}"
        )

        result.update({
            f"{cname}_p": p,
            f"{cname}_r": r,
            f"{cname}_P_x": G[0],
            f"{cname}_P_y": G[1],
            f"{cname}_n": n,
            f"{cname}_rho1": round(rho1, 6),
            f"{cname}_z1": round(z1, 4),
            f"{cname}_chi2_exact": round(chi_exact, 3),
            f"{cname}_chi2_equal": round(chi_equal, 3),
            f"{cname}_bins": ",".join(str(o) for o in obs),
            f"{cname}_shuffle_emp_p_z": round(emp_p_z, 4),
            f"{cname}_distinct_carries": distinct,
            f"{cname}_corr_c_x": round(carry_corr_x, 4),
            f"{cname}_corr_c_k": round(carry_corr_k, 4),
            f"{cname}_biased_ctrl_chi2": round(chi_b, 1),
            f"{cname}_pass": passed,
        })

    confirmed = curves_pass >= 3
    verdict = "CONFIRMED" if confirmed else "REFUTED"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9757_padic_carry] elapsed={elapsed:.3f}s\n")
    print(
        f"\nSummary: curves_pass={curves_pass}/4 (equal-expectation chi2: {curves_pass_equal}/4), "
        f"verdict={verdict}, steps={total_steps}, x-mod-p checks={mod_checks}, "
        f"Z/p^2 curve checks={curve_p2_checks}, lift checks={lift_checks}, "
        f"positive controls hit={controls_hit}/4, violations={violations}"
    )

    result.update({
        "ok": violations == 0 and controls_hit == len(CURVES),
        "curves_pass": curves_pass,
        "curves_pass_equal_expectation": curves_pass_equal,
        "hypothesis_confirmed": confirmed,
        "verdict": verdict,
        "total_steps": total_steps,
        "mod_p_checks": mod_checks,
        "curve_mod_p2_checks": curve_p2_checks,
        "lift_checks": lift_checks,
        "positive_controls_hit": controls_hit,
        "violations": violations,
    })
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)


if __name__ == "__main__":
    main()
