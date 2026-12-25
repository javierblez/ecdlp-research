#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9208:
Distinguished-point Pollard Kangaroo on y^2 = x^3 + 7 over F_1048583.

Computes exact #E(F_p) by quadratic-character summation, finds its
largest prime-order subgroup <P> of order r, and runs 30 deterministic
interval ECDLP targets Q_j=[k_j]P (k_j in [0,65536)) with a symmetric
alternating tame/wild Kangaroo solver:
  - L=16 deterministic jumps with mean 128 = sqrt(W)/2;
  - DP mask x & 15 == 0 (density 1/16, D=16);
  - hash table storing tame/wild DPs until a cross collision is found;
  - total steps counted as all jumps made by both kangaroos.

Verifies [r]P=O on the generator and [k_rec]P=Q_j on every recovery,
and compares mean/median steps to 2*sqrt(W)+2*D = 544.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite benchmark only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9208
P_MOD = 1048583
B_CURVE = 7
W = 1 << 16
N_TARGETS = 30
DP_MASK = 15
D_DP = 16
JUMP_TABLE = (1, 2, 4, 8, 16, 32, 64, 100,
              156, 192, 224, 240, 248, 252, 254, 255)
THEORY = int(round(2 * math.isqrt(W) + 2 * D_DP))  # 544


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n):
    fac = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            c = 0
            while m % d == 0:
                m //= d
                c += 1
            fac.append((d, c))
        d += 1 if d == 2 else 2
    if m > 1:
        fac.append((m, 1))
    return fac


def ec_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 % p) * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, b):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        k >>= 1
    return R


def main():
    t0 = time.perf_counter()
    p = P_MOD
    b = B_CURVE
    violations = 0
    prime_ok = is_prime_trial(p)
    if not prime_ok:
        violations += 1

    # Exact #E(F_p) via quadratic character table built from squares.
    L = [-1] * p
    L[0] = 0
    for y in range(1, (p - 1) // 2 + 1):
        L[(y * y) % p] = 1
    char_sum = 0
    for x in range(p):
        char_sum += L[(x * x % p * x + b) % p]
    order = p + 1 + char_sum
    facs = factorize(order)
    r = max(q for q, _ in facs)
    r_prime_ok = is_prime_trial(r)
    cofactor = order // r
    order_factor_ok = (cofactor * r == order and r > 1 and r_prime_ok)
    if not order_factor_ok:
        violations += 1

    # Deterministic generator P of exact order r.
    def sqrt_mod(a):
        a %= p
        if a == 0:
            return 0
        if pow(a, (p - 1) // 2, p) != 1:
            return None
        rr = pow(a, (p + 1) // 4, p)  # p = 3 mod 4
        return rr if rr * rr % p == a else None

    Pgen = None
    for x0 in range(1, 2000):
        yy = sqrt_mod((pow(x0, 3, p) + b) % p)
        if yy is None or yy == 0:
            continue
        H = ec_mul(cofactor, (x0, yy), p, b)
        if H is not None and ec_mul(r, H, p, b) is None:
            Pgen = H
            break
    generator_ok = (Pgen is not None and ec_mul(r, Pgen, p, b) is None
                    and Pgen is not None)
    if not generator_ok:
        violations += 1

    jump_pts = [ec_mul(s, Pgen, p, b) for s in JUMP_TABLE]
    jump_mean = sum(JUMP_TABLE) / len(JUMP_TABLE)

    def jump_idx(Pt):
        if Pt is None:
            return 0
        x = Pt[0]
        return ((x >> 4) ^ (x >> 8)) & (len(JUMP_TABLE) - 1)

    def kangaroo(k):
        tame = ec_mul(W // 2, Pgen, p, b)
        t_exp = W // 2
        wild = ec_mul(k, Pgen, p, b)
        w_exp = 0
        table = {}
        steps = 0
        while steps < 20000:
            # Tame jump.
            j = jump_idx(tame)
            tame = ec_add(tame, jump_pts[j], p, b)
            t_exp += JUMP_TABLE[j]
            steps += 1
            if tame is not None and (tame[0] & DP_MASK) == 0:
                if tame in table and table[tame][0] == "W":
                    k_rec = (t_exp - table[tame][1]) % r
                    return k_rec, steps
                table[tame] = ("T", t_exp % r)
            # Wild jump.
            j = jump_idx(wild)
            wild = ec_add(wild, jump_pts[j], p, b)
            w_exp += JUMP_TABLE[j]
            steps += 1
            if wild is not None and (wild[0] & DP_MASK) == 0:
                if wild in table and table[wild][0] == "T":
                    k_rec = (table[wild][1] - w_exp) % r
                    return k_rec, steps
                table[wild] = ("W", w_exp % r)
        return None, steps

    rng = random.Random(SEED)
    ks = []
    while len(ks) < N_TARGETS:
        k = rng.randrange(0, W)
        if k not in ks:
            ks.append(k)

    steps_list = []
    recovered_ok = 0
    target_equation_ok = 0
    exact_k_matches = 0
    mod_order_matches = 0
    for k in ks:
        Q = ec_mul(k, Pgen, p, b)
        if Q is not None and ec_mul(k % r, Pgen, p, b) == Q:
            target_equation_ok += 1
        else:
            violations += 1
        k_rec, steps = kangaroo(k)
        steps_list.append(steps)
        if k_rec is not None and ec_mul(k_rec, Pgen, p, b) == Q:
            recovered_ok += 1
        else:
            violations += 1
        if k_rec is not None and (k_rec - k) % r == 0:
            mod_order_matches += 1
        else:
            violations += 1
        if k_rec == k:
            exact_k_matches += 1

    mean_steps = sum(steps_list) / float(len(steps_list))
    sorted_steps = sorted(steps_list)
    median_steps = (sorted_steps[len(sorted_steps) // 2]
                    if len(sorted_steps) % 2 == 1
                    else (sorted_steps[len(sorted_steps) // 2 - 1] +
                          sorted_steps[len(sorted_steps) // 2]) / 2.0)
    ratio = mean_steps / float(THEORY)
    within_band = (0.85 <= ratio <= 1.15)
    computation_ok = (
        violations == 0
        and prime_ok and order_factor_ok and generator_ok
        and target_equation_ok == N_TARGETS
        and recovered_ok == N_TARGETS
        and mod_order_matches == N_TARGETS
    )
    hyp_ok = computation_ok and within_band

    out = {
        "task_id": "T-9208",
        "seed": SEED,
        "p": p,
        "curve_b": b,
        "W": W,
        "L_jumps": len(JUMP_TABLE),
        "jump_mean": round(jump_mean, 6),
        "jump_table": ",".join(str(s) for s in JUMP_TABLE),
        "dp_mask": DP_MASK,
        "dp_density_denominator": D_DP,
        "order": order,
        "order_factors": "*".join(
            f"{q}^{e}" if e > 1 else str(q) for q, e in facs),
        "largest_prime_r": r,
        "cofactor": cofactor,
        "order_exact_ok": order_factor_ok,
        "target_count": N_TARGETS,
        "targets_group_equation_ok": target_equation_ok,
        "recovered_group_equation_ok": recovered_ok,
        "recovery_rate_pct": round(100.0 * recovered_ok / N_TARGETS, 4),
        "mod_r_match_ok": mod_order_matches,
        "exact_integer_k_matches": exact_k_matches,
        "total_steps": sum(steps_list),
        "mean_steps": round(mean_steps, 6),
        "median_steps": round(median_steps, 6),
        "min_steps": min(steps_list),
        "max_steps": max(steps_list),
        "theory_544": THEORY,
        "ratio_to_544": round(ratio, 6),
        "within_15pct_band": within_band,
        "band_low": round(0.85 * THEORY, 3),
        "band_high": round(1.15 * THEORY, 3),
        "r_less_than_W": (r < W),
        "computation_ok": computation_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if hyp_ok else "falsified",
        "ok": hyp_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9208 in {elapsed:.3f}s; order={order}, r={r}, "
        f"cofactor={cofactor}, generator_ok={generator_ok}, "
        f"recovered={recovered_ok}/{N_TARGETS}, mean={mean_steps:.3f}, "
        f"median={median_steps:.3f}, ratio={ratio:.4f} "
        f"(band [0.85,1.15]), verdict={out['hypothesis_verdict']}, "
        f"violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
