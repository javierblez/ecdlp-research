#!/usr/bin/env python3
r"""
T-9510 Verifier: Empirical test of 6-fold automorphism-orbit Pollard rho speedup
and fruitless-cycle overhead on certified prime-order j = 0 CM curves (r in [2^14, 2^18]).

Pure Python standard library only. Deterministic (SEED = 9510).
Certifies prime order r via Hasse-interval BSGS + UNREDUCED [r]P = O, [r-1]P = -P,
and phi(P) = [lambda]P. Verifies 100% of recovered discrete logs via UNREDUCED [n]P = Q.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9510
L_BRANCHES = 32
TRIALS_PRIMARY = 30
TRIALS_EXTENDED = 120


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) >> 1, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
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


def ec_add(P, Q, p: int):
    """Affine addition on j = 0 curve y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact unreduced double-and-add (NEVER reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, p)
        addend = ec_add(addend, addend, p)
        k >>= 1
    return res


def find_cube_root_unity(m: int) -> int:
    assert m % 3 == 1
    exp = (m - 1) // 3
    for g in range(2, m):
        w = pow(g, exp, m)
        if w != 1 and (w * w + w + 1) % m == 0:
            return w
    raise RuntimeError(f"No cube root of unity mod {m}")


def hasse_j0_prime_order(b: int, p: int):
    """Certify prime order r in [2^14, 2^18] on y^2 = x^3 + b via Hasse BSGS + unreduced [r]P = O."""
    P = None
    for x in range(1, 300):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            break
    if P is None:
        return None

    bound = math.isqrt(4 * p) + 1
    lo = p + 1 - bound
    hi = p + 1 + bound
    m = math.isqrt(2 * bound) + 2

    baby = {}
    cur = None
    for j in range(m + 1):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, p)

    step = ec_mul_unreduced(m, P, p)
    Q = ec_mul_unreduced(lo, P, p)
    cands = set()
    max_i = (hi - lo) // m + 2
    for i in range(max_i + 1):
        if Q in baby:
            r = lo + i * m - baby[Q]
            if lo <= r <= hi and r > 0:
                cands.add(r)
        Q = ec_add(Q, step, p)

    if len(cands) != 1:
        return None
    r = next(iter(cands))
    if not ((1 << 14) <= r <= (1 << 18)) or not is_prime(r) or not (2 * r > hi):
        return None
    if r == p or r % 3 != 1:
        return None
    if ec_mul_unreduced(r, P, p) is not None:
        return None
    if ec_mul_unreduced(r - 1, P, p) != ec_neg(P, p):
        return None

    beta = find_cube_root_unity(p)
    phi_P = ((beta * P[0]) % p, P[1])
    lam1 = find_cube_root_unity(r)
    lam2 = (lam1 * lam1) % r
    if ec_mul_unreduced(lam1, P, p) == phi_P:
        lam = lam1
    elif ec_mul_unreduced(lam2, P, p) == phi_P:
        lam = lam2
    else:
        return None
    return (r, P, beta, lam)


def find_5_j0_curves():
    """Find 5 certified prime-order j = 0 CM curves spanning r in [2^14, 2^18]."""
    anchors = [20000, 40000, 80000, 140000, 220000]
    curves = []
    for start in anchors:
        p = start | 1
        found = None
        while p < (1 << 18) - 2000:
            if p % 3 == 1 and is_prime(p):
                for b in range(2, 30):
                    res = hasse_j0_prime_order(b, p)
                    if res is not None:
                        r, P, beta, lam = res
                        found = (p, b, r, P, beta, lam)
                        break
                if found is not None:
                    break
            p += 2
        assert found is not None, f"Failed to find prime-order j=0 curve near {start}"
        curves.append(found)
    return curves


def canon_mode_A(R, a: int, b: int, p: int, r: int, beta: int, beta2: int, lam: int, lam2: int):
    return R, a, b, 1


def canon_mode_B(R, a: int, b: int, p: int, r: int, beta: int, beta2: int, lam: int, lam2: int):
    if R is None:
        return None, a, b, 1
    x, y = R
    ny = p - y
    if ny < y:
        return (x, ny), (-a) % r, (-b) % r, -1
    return R, a, b, 1


def canon_mode_C(R, a: int, b: int, p: int, r: int, beta: int, beta2: int, lam: int, lam2: int):
    """Canonicalize to unique <-phi>-orbit representative: min{x, beta*x, beta^2*x} and min(y, p-y)."""
    if R is None:
        return None, a, b, 1
    x, y = R
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        xc, mult = x, 1
    elif x1 <= x2:
        xc, mult = x1, lam
    else:
        xc, mult = x2, lam2
    ny = p - y
    if ny < y:
        yc = ny
        mult = (-mult) % r
    else:
        yc = y
    if mult == 1:
        return (xc, yc), a, b, 1
    return (xc, yc), (a * mult) % r, (b * mult) % r, mult


def solve_rho_brent(P, Q, p: int, r: int, beta: int, lam: int, mode: str,
                    step_pts, step_a, step_b, rng: random.Random):
    """
    L = 32 r-adding Pollard rho with O(1)-memory Brent cycle detection in Mode A, B, or C.
    Modes B and C use stateless deterministic 2-cycle lookahead/escape (falling back to doubling 2*R
    whenever u1 == -1 (mod r) and part_idx(R1c) == j, or R1c == R). Restarts with a re-salted
    partition if a residual higher-order fruitless cycle occurs, honestly counting all steps/ops.
    """
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    neg1_r = r - 1
    canon = {"A": canon_mode_A, "B": canon_mode_B, "C": canon_mode_C}[mode]

    walk_steps = 0
    total_ec_ops = 0
    escape_events = 0
    fruitless_restarts = 0

    for attempt in range(50):
        salt = (attempt * 2654435761) & 0xFFFFFFFF

        def part_idx(R):
            if R is None:
                return 0
            x = R[0] ^ salt
            return ((x * 2654435761) ^ (x >> 7)) & 31

        def f_step(R, a: int, b: int):
            nonlocal walk_steps, total_ec_ops, escape_events
            walk_steps += 1
            j = part_idx(R)
            R1 = ec_add(R, step_pts[j], p)
            total_ec_ops += 1
            a1 = (a + step_a[j]) % r
            b1 = (b + step_b[j]) % r
            R1c, a1c, b1c, u1 = canon(R1, a1, b1, p, r, beta, beta2, lam, lam2)

            if mode != "A":
                is_neg_unit = (u1 == -1 or u1 == neg1_r)
                if R1c == R or (is_neg_unit and part_idx(R1c) == j):
                    escape_events += 1
                    R2 = ec_add(R, R, p)
                    total_ec_ops += 1
                    R2c, a2c, b2c, _ = canon(R2, (2 * a) % r, (2 * b) % r, p, r, beta, beta2, lam, lam2)
                    return R2c, a2c, b2c
            return R1c, a1c, b1c

        a0 = rng.randint(1, r - 1)
        b0 = rng.randint(1, r - 1)
        R0 = ec_add(ec_mul_unreduced(a0, P, p), ec_mul_unreduced(b0, Q, p), p)
        R0, a0, b0, _ = canon(R0, a0, b0, p, r, beta, beta2, lam, lam2)

        power = 1
        lam_len = 1
        tort, ta, tb = R0, a0, b0
        hare, ha, hb = f_step(R0, a0, b0)

        while tort != hare:
            if power == lam_len:
                tort, ta, tb = hare, ha, hb
                power <<= 1
                lam_len = 0
            hare, ha, hb = f_step(hare, ha, hb)
            lam_len += 1

        db = (tb - hb) % r
        if db != 0:
            n_rec = ((ha - ta) * pow(db, -1, r)) % r
            return n_rec, walk_steps, total_ec_ops, escape_events, fruitless_restarts
        fruitless_restarts += 1

    raise RuntimeError(f"Failed to solve in mode {mode} after 50 restarts")


def run_benchmark(curves, trials_per_curve: int, seed: int, label: str):
    rng = random.Random(seed)
    violations = 0
    all_steps = {"A": [], "B": [], "C": []}
    all_ops = {"A": [], "B": [], "C": []}
    all_norm = {"A": [], "B": [], "C": []}
    all_esc = {"A": 0, "B": 0, "C": 0}
    all_restarts = {"A": 0, "B": 0, "C": 0}
    verified = {"A": 0, "B": 0, "C": 0}
    curve_stats = []

    for ci, (p, b_coeff, r, P, beta, lam) in enumerate(curves):
        sqrt_pi_r_2 = math.sqrt(math.pi * r / 2.0)
        c_steps = {"A": [], "B": [], "C": []}
        c_ops = {"A": [], "B": [], "C": []}

        for _ in range(trials_per_curve):
            # Independent step table per trial, shared identically across Modes A, B, C
            step_a = [rng.randint(1, r - 1) for _ in range(L_BRANCHES)]
            step_b = [rng.randint(1, r - 1) for _ in range(L_BRANCHES)]
            n_sec = rng.randint(2, r - 2)
            Q = ec_mul_unreduced(n_sec, P, p)
            step_pts = [
                ec_add(ec_mul_unreduced(sa, P, p), ec_mul_unreduced(sb, Q, p), p)
                for sa, sb in zip(step_a, step_b)
            ]

            for mode in ("A", "B", "C"):
                n_rec, w_steps, ec_ops, esc, restarts = solve_rho_brent(
                    P, Q, p, r, beta, lam, mode, step_pts, step_a, step_b, rng
                )
                if n_rec == n_sec and ec_mul_unreduced(n_rec, P, p) == Q:
                    verified[mode] += 1
                else:
                    violations += 1
                c_steps[mode].append(w_steps)
                c_ops[mode].append(ec_ops)
                all_steps[mode].append(w_steps)
                all_ops[mode].append(ec_ops)
                all_norm[mode].append(w_steps / sqrt_pi_r_2)
                all_esc[mode] += esc
                all_restarts[mode] += restarts

        mA = statistics.mean(c_steps["A"])
        mB = statistics.mean(c_steps["B"])
        mC = statistics.mean(c_steps["C"])
        curve_stats.append((p, b_coeff, r, mA / sqrt_pi_r_2, mB / sqrt_pi_r_2, mC / sqrt_pi_r_2, mA / mB, mA / mC))
        print(
            f"[{label}] Curve {ci+1}: p={p} b={b_coeff} r={r} | "
            f"normA={mA/sqrt_pi_r_2:.3f} normB={mB/sqrt_pi_r_2:.3f} normC={mC/sqrt_pi_r_2:.3f} | "
            f"S2={mA/mB:.3f} S6={mA/mC:.3f}",
            file=sys.stderr,
        )

    n_tot = len(all_norm["A"])
    normA = statistics.mean(all_norm["A"])
    normB = statistics.mean(all_norm["B"])
    normC = statistics.mean(all_norm["C"])
    seA = statistics.stdev(all_norm["A"]) / math.sqrt(n_tot)
    seB = statistics.stdev(all_norm["B"]) / math.sqrt(n_tot)
    seC = statistics.stdev(all_norm["C"]) / math.sqrt(n_tot)

    S2_norm = normA / normB
    S6_norm = normA / normC
    S2_raw = sum(all_steps["A"]) / sum(all_steps["B"])
    S6_raw = sum(all_steps["A"]) / sum(all_steps["C"])
    S2_ops = sum(all_ops["A"]) / sum(all_ops["B"])
    S6_ops = sum(all_ops["A"]) / sum(all_ops["C"])
    escB_pct = 100.0 * all_esc["B"] / sum(all_steps["B"])
    escC_pct = 100.0 * all_esc["C"] / sum(all_steps["C"])

    return {
        "n_tot": n_tot,
        "verified": verified,
        "violations": violations,
        "normA": normA, "seA": seA,
        "normB": normB, "seB": seB,
        "normC": normC, "seC": seC,
        "S2_norm": S2_norm, "S2_raw": S2_raw, "S2_ops": S2_ops,
        "S6_norm": S6_norm, "S6_raw": S6_raw, "S6_ops": S6_ops,
        "escB": all_esc["B"], "stepsB": sum(all_steps["B"]), "escB_pct": escB_pct,
        "escC": all_esc["C"], "stepsC": sum(all_steps["C"]), "escC_pct": escC_pct,
        "restarts": all_restarts,
        "curve_stats": curve_stats,
    }


def main():
    t0 = time.perf_counter()
    curves = find_5_j0_curves()
    violations = 0

    for p, b_coeff, r, P, beta, lam in curves:
        if not ((1 << 14) <= r <= (1 << 18) and p % 3 == 1 and is_prime(p) and is_prime(r)):
            violations += 1
        if ec_mul_unreduced(r, P, p) is not None or ec_mul_unreduced(r - 1, P, p) != ec_neg(P, p):
            violations += 1
        if ((beta * P[0]) % p, P[1]) != ec_mul_unreduced(lam, P, p):
            violations += 1

    pri = run_benchmark(curves, TRIALS_PRIMARY, SEED, "N=30")
    ext = run_benchmark(curves, TRIALS_EXTENDED, SEED + 1000, "N=120")
    violations += pri["violations"] + ext["violations"]

    elapsed = time.perf_counter() - t0
    print(
        f"Elapsed: {elapsed:.3f}s\n"
        f"Primary  (N=30/curve,  150/mode): normA={pri['normA']:.4f}+-{pri['seA']:.4f} normB={pri['normB']:.4f}+-{pri['seB']:.4f} normC={pri['normC']:.4f}+-{pri['seC']:.4f} | "
        f"S2={pri['S2_norm']:.4f} (raw {pri['S2_raw']:.4f}) S6={pri['S6_norm']:.4f} (raw {pri['S6_raw']:.4f}, ops {pri['S6_ops']:.4f}) | "
        f"escB={pri['escB_pct']:.3f}% escC={pri['escC_pct']:.3f}% rst={pri['restarts']}\n"
        f"Extended (N=120/curve, 600/mode): normA={ext['normA']:.4f}+-{ext['seA']:.4f} normB={ext['normB']:.4f}+-{ext['seB']:.4f} normC={ext['normC']:.4f}+-{ext['seC']:.4f} | "
        f"S2={ext['S2_norm']:.4f} (raw {ext['S2_raw']:.4f}) S6={ext['S6_norm']:.4f} (raw {ext['S6_raw']:.4f}, ops {ext['S6_ops']:.4f}) | "
        f"escB={ext['escB_pct']:.3f}% escC={ext['escC_pct']:.3f}% rst={ext['restarts']} | violations={violations}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9510",
        "seed": SEED,
        "curves_count": len(curves),
        "L_branches": L_BRANCHES,
        "primary_trials_per_curve": TRIALS_PRIMARY,
        "primary_verified_total": sum(pri["verified"].values()),
        "primary_norm_A_mean": round(pri["normA"], 6),
        "primary_norm_A_se": round(pri["seA"], 6),
        "primary_norm_B_mean": round(pri["normB"], 6),
        "primary_norm_B_se": round(pri["seB"], 6),
        "primary_norm_C_mean": round(pri["normC"], 6),
        "primary_norm_C_se": round(pri["seC"], 6),
        "primary_S2_norm": round(pri["S2_norm"], 6),
        "primary_S2_raw": round(pri["S2_raw"], 6),
        "primary_S2_ops": round(pri["S2_ops"], 6),
        "primary_S6_norm": round(pri["S6_norm"], 6),
        "primary_S6_raw": round(pri["S6_raw"], 6),
        "primary_S6_ops": round(pri["S6_ops"], 6),
        "primary_escB_pct": round(pri["escB_pct"], 4),
        "primary_escC_pct": round(pri["escC_pct"], 4),
        "primary_restarts_B": pri["restarts"]["B"],
        "primary_restarts_C": pri["restarts"]["C"],
        "extended_trials_per_curve": TRIALS_EXTENDED,
        "extended_verified_total": sum(ext["verified"].values()),
        "extended_norm_A_mean": round(ext["normA"], 6),
        "extended_norm_A_se": round(ext["seA"], 6),
        "extended_norm_B_mean": round(ext["normB"], 6),
        "extended_norm_B_se": round(ext["seB"], 6),
        "extended_norm_C_mean": round(ext["normC"], 6),
        "extended_norm_C_se": round(ext["seC"], 6),
        "extended_S2_norm": round(ext["S2_norm"], 6),
        "extended_S2_raw": round(ext["S2_raw"], 6),
        "extended_S2_ops": round(ext["S2_ops"], 6),
        "extended_S6_norm": round(ext["S6_norm"], 6),
        "extended_S6_raw": round(ext["S6_raw"], 6),
        "extended_S6_ops": round(ext["S6_ops"], 6),
        "extended_escB_pct": round(ext["escB_pct"], 4),
        "extended_escC_pct": round(ext["escC_pct"], 4),
        "extended_restarts_B": ext["restarts"]["B"],
        "extended_restarts_C": ext["restarts"]["C"],
        "sqrt2_theory": round(math.sqrt(2.0), 6),
        "sqrt6_theory": round(math.sqrt(6.0), 6),
        "total_solves_verified": sum(pri["verified"].values()) + sum(ext["verified"].values()),
        "violations": violations,
    }
    print(
        f"T-9510 rho6: N=30 S6={pri['S6_norm']:.4f} (raw {pri['S6_raw']:.4f}, escC={pri['escC_pct']:.3f}%), "
        f"N=120 S6={ext['S6_norm']:.4f} (raw {ext['S6_raw']:.4f}, escC={ext['escC_pct']:.3f}%), "
        f"verified={result['total_solves_verified']}/2250, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
