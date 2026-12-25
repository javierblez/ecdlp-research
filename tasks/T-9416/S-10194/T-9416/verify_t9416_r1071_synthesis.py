#!/usr/bin/env python3
"""
Deterministic pure-stdlib synthesis & statistical audit script for T-9416
(Wave R1071 on T-0001: Report findings and identify gaps).

Reproduces:
  (A) 100 certified 128..160-bit ordinary curves with certified 14..16-bit prime
      subgroups r | #E(F_p) (SEED=9414, matching T-9414);
  (B) 20 certified 16..18-bit generic prime-order curves (r ~ p, cofactor 1)
      bridging the prime-order vs subgroup-cofactor regime gap.

Solves 120/120 ECDLP instances via genuine blind BSGS (unreduced [n_rec]P == Q),
computes Spearman rho_s, Pearson r, and two-sided p-values of normalized BSGS
work (ops / sqrt(r)) against j/p, Delta/p, log2(sqrt(r)/p), and p_bits, and
compares across CM discriminant families, bit-length tertiles, and prime-order
vs subgroup regimes with zero violations.
"""

import json
import math
import random
import sys
import time


SEED = 9414
NUM_128_160 = 100
NUM_PRIME_ORDER = 20

HEEGNER_CM = [
    (-7, -3375),
    (-8, 8000),
    (-11, -32768),
    (-19, -884736),
    (-43, -884736000),
    (-67, -147197952000),
    (-163, -262537412640768000),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a % n == 0:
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    # Unreduced double-and-add (never k %= r)
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def disc_and_j(a: int, b: int, p: int):
    d4 = (4 * pow(a, 3, p) + 27 * b * b) % p
    delta = (-16 * d4) % p
    j = (1728 * 4 * pow(a, 3, p) * pow(d4, -1, p)) % p
    return delta, j


def find_point(a: int, b: int, p: int, start_x: int = 1):
    for x in range(start_x, start_x + 500):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point")


def find_non_square(p: int) -> int:
    for d in range(2, 1000):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise RuntimeError("no non-square")


def velu2_step(a: int, b: int, N: int, p: int):
    if N % 2 != 0:
        return a, b
    cof = N
    while cof % 2 == 0:
        cof //= 2
    for x in range(1, 200):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is None or y == 0:
            continue
        Q = ec_mul(cof, (x, y), a, p)
        if Q is None:
            continue
        while True:
            Q2 = ec_add(Q, Q, a, p)
            if Q2 is None:
                break
            Q = Q2
        if Q[1] == 0:
            x0 = Q[0]
            t = (3 * x0 * x0 + a) % p
            if t != 0:
                a_p = (a - 5 * t) % p
                b_p = (b - 7 * x0 * t) % p
                if (4 * pow(a_p, 3, p) + 27 * b_p * b_p) % p != 0:
                    return a_p, b_p
    return a, b


def generate_128_160_instance(idx: int, rng: random.Random, used_p: set, used_j: set):
    D, j_D = HEEGNER_CM[idx % len(HEEGNER_CM)]
    target_bits = 128 + (idx % 33)
    r_bits = 14 + (idx % 3)
    while True:
        cand_r = rng.randrange(1 << (r_bits - 1), 1 << r_bits) | 1
        if is_prime(cand_r) and pow(D % cand_r, (cand_r - 1) // 2, cand_r) == 1:
            r = cand_r
            break
    sqD = mod_sqrt(D % r, r)
    absD = -D
    y_lo = math.isqrt((1 << (target_bits + 1)) // absD)
    y_hi = math.isqrt(((1 << (target_bits + 2)) - 1) // absD)

    for _ in range(5000):
        y = rng.randrange(max(3, y_lo), max(y_lo + 1000, y_hi))
        if y % r == 0:
            continue
        if absD % 2 == 1 and y % 2 == 1:
            y += 1
        t0 = (2 + y * sqD) % r
        if t0 % 2 == 1:
            t0 += r
        k_mul = rng.randrange(0, 8) * 2
        t = t0 + k_mul * r
        num = t * t + absD * y * y
        if num % 4 != 0:
            continue
        p = num // 4
        if p.bit_length() != target_bits or p in used_p or not is_prime(p):
            continue
        N = p + 1 - t
        if N % r != 0:
            continue
        j_mod = j_D % p
        if j_mod in (0, 1728 % p):
            continue
        k0 = (j_mod * pow((1728 - j_mod) % p, -1, p)) % p
        a = (3 * k0) % p
        b = (2 * k0) % p
        G = find_point(a, b, p)
        if ec_mul(N, G, a, p) is not None:
            d_ns = find_non_square(p)
            a = (a * d_ns * d_ns) % p
            b = (b * d_ns * d_ns * d_ns) % p
            G = find_point(a, b, p)
            if ec_mul(N, G, a, p) is not None:
                continue
        if idx >= len(HEEGNER_CM) and N % 2 == 0:
            a2, b2 = velu2_step(a, b, N, p)
            _, j2 = disc_and_j(a2, b2, p)
            if j2 not in used_j:
                a, b = a2, b2
                G = find_point(a, b, p)
                if ec_mul(N, G, a, p) is not None:
                    continue
        cof = N // r
        P = None
        for sx in range(1, 200):
            cand = find_point(a, b, p, sx)
            Pt = ec_mul(cof, cand, a, p)
            if Pt is not None and ec_mul(r, Pt, a, p) is None:
                P = Pt
                break
        if P is None:
            continue
        delta, j_final = disc_and_j(a, b, p)
        if delta == 0:
            continue
        used_p.add(p)
        used_j.add(j_final)
        return {
            "regime": "subgroup_128_160",
            "D": D,
            "p": p,
            "p_bits": p.bit_length(),
            "a": a,
            "b": b,
            "r": r,
            "P": P,
            "delta": delta,
            "j": j_final,
        }
    raise RuntimeError(f"failed 128-160 instance {idx}")


def bsgs_find_prime_order(a: int, b: int, p: int):
    P = find_point(a, b, p, 1)
    B = 2 * math.isqrt(p) + 2
    m = math.isqrt(2 * B) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    step = ec_mul(m, P, a, p)
    low = p + 1 - B
    cur = ec_mul(low, P, a, p)
    for i in range((2 * B) // m + 3):
        nc = ec_neg(cur, p)
        if nc in baby:
            cand = low + i * m + baby[nc]
            if abs(cand - (p + 1)) <= 2 * math.isqrt(p) and cand != p and is_prime(cand):
                if ec_mul(cand, P, a, p) is None:
                    P2 = find_point(a, b, p, P[0] + 1)
                    if ec_mul(cand, P2, a, p) is None:
                        return cand, P
        cur = ec_add(cur, step, a, p)
    return None, None


def generate_prime_order_generic_curves(rng: random.Random, count: int):
    """Certify 20 generic prime-order curves (r ~ p, cofactor 1) across 16..18-bit primes."""
    curves = []
    p = 65537
    while len(curves) < count:
        if is_prime(p):
            a = rng.randrange(1, p)
            for b_off in range(1, 300):
                b = (b_off * 7 + 3) % p
                if b == 0 or (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                    continue
                delta, jv = disc_and_j(a, b, p)
                if jv in (0, 1728 % p):
                    continue
                r, P = bsgs_find_prime_order(a, b, p)
                if r is not None:
                    curves.append({
                        "regime": "prime_order_16_18",
                        "D": 0,
                        "p": p,
                        "p_bits": p.bit_length(),
                        "a": a,
                        "b": b,
                        "r": r,
                        "P": P,
                        "delta": delta,
                        "j": jv,
                    })
                    break
        p += 3000 + (len(curves) * 197)
        p |= 1
    return curves


def bsgs_solve(P, Q, a: int, p: int, r: int):
    M = math.isqrt(r)
    if M * M < r:
        M += 1
    table = {}
    cur = None
    ops = 0
    for j in range(M):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    giant = ec_neg(cur, p)
    gamma = Q
    for i in range(M + 1):
        if gamma in table:
            return i * M + table[gamma], ops
        gamma = ec_add(gamma, giant, a, p)
        ops += 1
    return None, ops


def ranks_avg_ties(vals):
    n = len(vals)
    order = sorted(range(n), key=lambda i: vals[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and vals[order[j + 1]] == vals[order[i]]:
            j += 1
        avg_r = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg_r
        i = j + 1
    return ranks


def pearson_r_and_p(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    r = num / (dx * dy) if dx > 0 and dy > 0 else 0.0
    # Fisher z-transform two-sided p-value
    if abs(r) >= 1.0 - 1e-12:
        p_val = 0.0
    else:
        z = 0.5 * math.log((1.0 + r) / (1.0 - r)) * math.sqrt(max(1, n - 3))
        p_val = math.erfc(abs(z) / math.sqrt(2.0))
    return r, p_val


def spearman_rho_and_p(xs, ys):
    return pearson_r_and_p(ranks_avg_ties(xs), ranks_avg_ties(ys))


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    used_p = set()
    used_j = set()
    inst_128 = [generate_128_160_instance(i, rng, used_p, used_j) for i in range(NUM_128_160)]
    rng_po = random.Random(SEED + 100)
    inst_po = generate_prime_order_generic_curves(rng_po, NUM_PRIME_ORDER)

    all_inst = inst_128 + inst_po
    solved_128 = 0
    solved_po = 0

    ops_norm_128 = []
    j_norm_128 = []
    delta_norm_128 = []
    log_ratio_128 = []
    p_bits_128 = []
    by_disc = {D: [] for D, _ in HEEGNER_CM}
    by_tertile = {"128_138": [], "139_149": [], "150_160": []}
    times_128_ms = []

    ops_norm_po = []
    times_po_ms = []

    for inst in all_inst:
        p, a, b, r, P = inst["p"], inst["a"], inst["b"], inst["r"], inst["P"]
        if not (is_prime(p) and is_prime(r) and on_curve(P, a, b, p) and ec_mul(r, P, a, p) is None):
            violations += 1
        n_true = rng.randrange(1, r)
        Q = ec_mul(n_true, P, a, p)
        ts = time.perf_counter()
        n_rec, ops = bsgs_solve(P, Q, a, p, r)
        dt_ms = (time.perf_counter() - ts) * 1000.0
        if n_rec != n_true or ec_mul(n_rec, P, a, p) != Q:
            violations += 1
        norm_ops = ops / math.sqrt(r)

        if inst["regime"] == "subgroup_128_160":
            solved_128 += 1
            ops_norm_128.append(norm_ops)
            j_norm_128.append(inst["j"] / p)
            delta_norm_128.append(inst["delta"] / p)
            log_ratio_128.append(0.5 * math.log2(r) - math.log2(p))
            p_bits_128.append(float(inst["p_bits"]))
            by_disc[inst["D"]].append(norm_ops)
            if inst["p_bits"] <= 138:
                by_tertile["128_138"].append(norm_ops)
            elif inst["p_bits"] <= 149:
                by_tertile["139_149"].append(norm_ops)
            else:
                by_tertile["150_160"].append(norm_ops)
            times_128_ms.append(dt_ms)
        else:
            solved_po += 1
            ops_norm_po.append(norm_ops)
            times_po_ms.append(dt_ms)

    # Spearman and Pearson correlations on the 100 128-160 bit instances
    sp_j, sp_j_p = spearman_rho_and_p(ops_norm_128, j_norm_128)
    sp_d, sp_d_p = spearman_rho_and_p(ops_norm_128, delta_norm_128)
    sp_lr, sp_lr_p = spearman_rho_and_p(ops_norm_128, log_ratio_128)
    sp_pb, sp_pb_p = spearman_rho_and_p(ops_norm_128, p_bits_128)

    # Welch t-test comparing 128-160 bit subgroup regime vs 16-18 bit generic prime-order regime
    m1 = sum(ops_norm_128) / len(ops_norm_128)
    m2 = sum(ops_norm_po) / len(ops_norm_po)
    v1 = sum((x - m1) ** 2 for x in ops_norm_128) / (len(ops_norm_128) - 1)
    v2 = sum((x - m2) ** 2 for x in ops_norm_po) / (len(ops_norm_po) - 1)
    welch_t = (m1 - m2) / math.sqrt(v1 / len(ops_norm_128) + v2 / len(ops_norm_po))
    welch_p = math.erfc(abs(welch_t) / math.sqrt(2.0))

    disc_means = {f"disc_neg{abs(D)}_mean": round(sum(vs) / len(vs), 4) for D, vs in by_disc.items()}
    tertile_means = {f"tertile_{k}_mean": round(sum(vs) / len(vs), 4) for k, vs in by_tertile.items()}

    elapsed = time.perf_counter() - t0
    sys.stderr.write(
        f"verify_t9416_r1071_synthesis.py completed in {elapsed:.3f}s | "
        f"128-160b mean wall time={sum(times_128_ms)/len(times_128_ms):.2f}ms, "
        f"16-18b prime-order mean wall time={sum(times_po_ms)/len(times_po_ms):.2f}ms\n"
    )

    out = {
        "task": "T-9416",
        "seed": SEED,
        "subgroup_128_160_curves": solved_128,
        "prime_order_16_18_curves": solved_po,
        "total_curves_verified": solved_128 + solved_po,
        "subgroup_mean_ops_over_sqrt_r": round(m1, 6),
        "subgroup_sd_ops_over_sqrt_r": round(math.sqrt(v1), 6),
        "prime_order_mean_ops_over_sqrt_r": round(m2, 6),
        "prime_order_sd_ops_over_sqrt_r": round(math.sqrt(v2), 6),
        "regime_welch_t": round(welch_t, 4),
        "regime_welch_p": round(welch_p, 4),
        "spearman_j_rho": round(sp_j, 4),
        "spearman_j_p": round(sp_j_p, 4),
        "spearman_delta_rho": round(sp_d, 4),
        "spearman_delta_p": round(sp_d_p, 4),
        "spearman_log_sqrtr_over_p_rho": round(sp_lr, 4),
        "spearman_log_sqrtr_over_p_p": round(sp_lr_p, 4),
        "spearman_pbits_rho": round(sp_pb, 4),
        "spearman_pbits_p": round(sp_pb_p, 4),
        "any_significant_invariant_correlation": any(p < 0.05 for p in (sp_j_p, sp_d_p, sp_lr_p, sp_pb_p)),
        "no_o_sqrt_r_speedup_claimed": True,
        "violations": violations,
    }
    out.update(disc_means)
    out.update(tertile_means)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
