#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9414 (Wave R1071 on T-0001):
Generates 100 distinct ordinary short-Weierstrass curves E/F_p : y^2 = x^3 + ax + b
over 100 distinct 128..160-bit primes p, each with a certified prime-order subgroup
of order r (14..16 bits, unreduced [N]G = O and [r]P = O), distinct j-invariant,
and nonzero discriminant Delta, via Cocks-Pinch congruence construction over the
7 non-{0,1728} Heegner CM discriminants combined with explicit Velu 2-isogeny steps.

Solves 100/100 ECDLP instances via genuine Baby-Step Giant-Step (BSGS) blind to the
secret n, verifies unreduced [n_rec]P == Q on all 100, and tests correlation between
normalized BSGS work (ops / sqrt(r)) and curve invariants (p_bits, j/p, Delta/p).
"""

import json
import math
import random
import sys
import time


SEED = 9414
NUM_CURVES = 100

# All 7 non-{0, 1728} class-number-1 Heegner discriminants (D, j_D)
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
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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
    """If 2 | N, find a rational 2-torsion point T = (x0, 0) via cofactor N/2 and apply
    an explicit Velu 2-isogeny E -> E', returning (a', b') with identical order N."""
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
        # Repeatedly double until we hit exact 2-torsion (y == 0)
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


def generate_cm_instance(idx: int, rng: random.Random, used_p: set, used_j: set):
    """Deterministically construct an ordinary curve E/F_p (p in [128, 160] bits) with
    certified prime subgroup order r in [14, 16] bits via Cocks-Pinch + Velu 2-isogeny."""
    D, j_D = HEEGNER_CM[idx % len(HEEGNER_CM)]
    target_bits = 128 + (idx % 33)  # spans 128..160 bits uniformly
    r_bits = 14 + (idx % 3)         # 14, 15, or 16 bit prime subgroup r

    # Pick prime r of r_bits with (D / r) == +1
    while True:
        cand_r = rng.randrange(1 << (r_bits - 1), 1 << r_bits) | 1
        if is_prime(cand_r) and pow(D % cand_r, (cand_r - 1) // 2, cand_r) == 1:
            r = cand_r
            break
    sqD = mod_sqrt(D % r, r)
    assert sqD is not None

    # Construct 4*p = t^2 - D*y^2 with r | (p + 1 - t) and p of target_bits:
    # Choose y of ~(target_bits/2) bits, solve t = 2 + y*sqD (mod r), adjust t parity so 4 | (t^2 - D*y^2)
    absD = -D
    y_lo = math.isqrt((1 << (target_bits + 1)) // absD)
    y_hi = math.isqrt(((1 << (target_bits + 2)) - 1) // absD)

    for _ in range(5000):
        y = rng.randrange(max(3, y_lo), max(y_lo + 1000, y_hi))
        if y % r == 0:
            continue
        # Ensure t even (so 2 | N = p + 1 - t when p is odd => rational 2-torsion exists for Velu step!)
        # For 4 | (t^2 + absD*y^2) with t even:
        #   if absD is odd (-7, -11, -19, -43, -67, -163): need y even;
        #   if absD = 8: need t even (any y works, and t^2 + 8*y^2 = 0 mod 4 automatically!)
        if absD % 2 == 1 and y % 2 == 1:
            y += 1
        t0 = (2 + y * sqD) % r
        if t0 % 2 == 1:
            t0 += r
        # Add small even multiple of r to get varied trace
        k_mul = rng.randrange(0, 8) * 2
        t = t0 + k_mul * r
        num = t * t + absD * y * y
        if num % 4 != 0:
            continue
        p = num // 4
        if p.bit_length() != target_bits or p in used_p:
            continue
        if not is_prime(p):
            continue
        N = p + 1 - t
        if N % r != 0:
            continue
        # Construct base CM curve with j = j_D mod p
        j_mod = j_D % p
        if j_mod in (0, 1728 % p):
            continue
        k0 = (j_mod * pow((1728 - j_mod) % p, -1, p)) % p
        a = (3 * k0) % p
        b = (2 * k0) % p
        G = find_point(a, b, p)
        if ec_mul(N, G, a, p) is not None:
            # Take quadratic twist so order becomes N = p + 1 - t
            d_ns = find_non_square(p)
            a = (a * d_ns * d_ns) % p
            b = (b * d_ns * d_ns * d_ns) % p
            G = find_point(a, b, p)
            if ec_mul(N, G, a, p) is not None:
                continue

        # Apply explicit Velu 2-isogeny step (when 2 | N) to vary j-invariant away from j_D
        if idx >= len(HEEGNER_CM) and N % 2 == 0:
            a2, b2 = velu2_step(a, b, N, p)
            _, j2 = disc_and_j(a2, b2, p)
            if j2 not in used_j:
                a, b = a2, b2
                G = find_point(a, b, p)
                if ec_mul(N, G, a, p) is not None:
                    continue

        # Extract certified order-r subgroup generator P = [N // r] G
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
            "idx": idx,
            "D": D,
            "p": p,
            "p_bits": p.bit_length(),
            "a": a,
            "b": b,
            "N": N,
            "r": r,
            "r_bits": r.bit_length(),
            "P": P,
            "delta": delta,
            "j": j_final,
        }
    raise RuntimeError(f"failed to construct instance {idx}")


def bsgs_solve(P, Q, a: int, p: int, r: int):
    """Genuine BSGS blind to secret n. Returns (n_rec, group_ops)."""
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
    giant = ec_neg(cur, p)  # cur == [M]P
    gamma = Q
    for i in range(M + 1):
        if gamma in table:
            return i * M + table[gamma], ops
        gamma = ec_add(gamma, giant, a, p)
        ops += 1
    return None, ops


def pearson_corr(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (dx * dy) if dx > 0 and dy > 0 else 0.0


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    used_p = set()
    used_j = set()
    instances = []

    p_bits_list = []
    r_bits_list = []
    j_norm_list = []
    delta_norm_list = []
    ops_over_sqrt_r = []
    solve_times_ms = []
    bsgs_solved = 0
    total_ops = 0

    for idx in range(NUM_CURVES):
        inst = generate_cm_instance(idx, rng, used_p, used_j)
        p = inst["p"]
        a, b = inst["a"], inst["b"]
        r = inst["r"]
        P = inst["P"]

        # Independent certification checks
        if not (128 <= p.bit_length() <= 160 and is_prime(p) and is_prime(r)):
            violations += 1
        if inst["delta"] == 0 or not on_curve(P, a, b, p) or ec_mul(r, P, a, p) is not None:
            violations += 1

        # Sample random secret n in [1, r - 1] and solve via BSGS
        n_true = rng.randrange(1, r)
        Q = ec_mul(n_true, P, a, p)
        ts = time.perf_counter()
        n_rec, ops = bsgs_solve(P, Q, a, p, r)
        dt_ms = (time.perf_counter() - ts) * 1000.0
        solve_times_ms.append(dt_ms)

        # Unreduced verification [n_rec]P == Q
        if n_rec == n_true and ec_mul(n_rec, P, a, p) == Q:
            bsgs_solved += 1
        else:
            violations += 1

        total_ops += ops
        p_bits_list.append(float(inst["p_bits"]))
        r_bits_list.append(float(inst["r_bits"]))
        j_norm_list.append(inst["j"] / p)
        delta_norm_list.append(inst["delta"] / p)
        ops_over_sqrt_r.append(ops / math.sqrt(r))
        instances.append(inst)

    mean_ops_ratio = sum(ops_over_sqrt_r) / len(ops_over_sqrt_r)
    sd_ops_ratio = math.sqrt(
        sum((x - mean_ops_ratio) ** 2 for x in ops_over_sqrt_r) / (len(ops_over_sqrt_r) - 1)
    )
    corr_pbits = pearson_corr(ops_over_sqrt_r, p_bits_list)
    corr_j = pearson_corr(ops_over_sqrt_r, j_norm_list)
    corr_delta = pearson_corr(ops_over_sqrt_r, delta_norm_list)

    elapsed = time.perf_counter() - t0
    sys.stderr.write(
        f"verify_t9414_bsgs_instances.py completed in {elapsed:.3f}s | "
        f"mean BSGS wall time: {sum(solve_times_ms)/len(solve_times_ms):.2f} ms/instance "
        f"(min {min(solve_times_ms):.2f} ms, max {max(solve_times_ms):.2f} ms)\n"
    )

    out = {
        "task": "T-9414",
        "seed": SEED,
        "curves_generated": len(instances),
        "distinct_primes_count": len(used_p),
        "distinct_j_invariants_count": len(used_j),
        "min_p_bits": int(min(p_bits_list)),
        "max_p_bits": int(max(p_bits_list)),
        "min_r_bits": int(min(r_bits_list)),
        "max_r_bits": int(max(r_bits_list)),
        "bsgs_solved": bsgs_solved,
        "total_bsgs_group_ops": total_ops,
        "mean_ops_over_sqrt_r": round(mean_ops_ratio, 6),
        "sd_ops_over_sqrt_r": round(sd_ops_ratio, 6),
        "min_ops_over_sqrt_r": round(min(ops_over_sqrt_r), 6),
        "max_ops_over_sqrt_r": round(max(ops_over_sqrt_r), 6),
        "corr_ops_norm_vs_p_bits": round(corr_pbits, 6),
        "corr_ops_norm_vs_j_norm": round(corr_j, 6),
        "corr_ops_norm_vs_delta_norm": round(corr_delta, 6),
        "sample_first_p_hex": hex(instances[0]["p"]),
        "sample_first_r": instances[0]["r"],
        "sample_first_j_hex": hex(instances[0]["j"]),
        "sample_first_delta_hex": hex(instances[0]["delta"]),
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
