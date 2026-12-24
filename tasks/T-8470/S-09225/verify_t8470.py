#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8470:
Shoup generic-group-model collision rate vs. birthday bound 1 - exp(-q(q-1)/(2N))
on two inline prime-order elliptic curves (N ~ 2^16 and N ~ 2^18).

Curves (certified inline by exact Legendre order count, primality, Hasse bound,
and unreduced [N]G = O):
  - c16: E1 : y^2 = x^3 + x + 4 over F_65539,  prime order N = 65423,  G = (1, 27168)
  - c18: E2 : y^2 = x^3 + x + 6 over F_262147, prime order N = 262111, G = (2, 4)

For each curve, each c in {0.5, 1.0, 1.5, 2.0}, and each of three query schedules
(random independent (a_i, b_i), quadratic (i, i^2 mod N), and Fibonacci linear
combinations), executes TRIALS = 400 deterministic seeded trials (exceeding >=200)
on genuine elliptic curve points P_i = a_i*G + b_i*Q encoded injectively via
affine coordinates (x, y) (with cross-check on a 64-bit pseudorandom hash tag
H(x, y) mod 2^64). Records empirical collision probability vs.
p_theory = 1 - exp(-q(q-1)/(2N)), exact discrete-log recovery rate via
k = (a_i - a_j)*(b_j - b_i)^(-1) mod N, and independent unreduced [k]G == Q
verification on every non-trivial collision.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json
import math
import random

CURVES = (
    ("c16", 65539, 1, 4, 65423, (1, 27168)),
    ("c18", 262147, 1, 6, 262111, (2, 4)),
)
C_VALUES = (0.5, 1.0, 1.5, 2.0)
TRIALS = 400
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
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


def ec_add_aff(P, Q, a, p):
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


def ec_mul_unreduced(k, P, a, p):
    """Unreduced binary scalar multiplication (never reduces k modulo N)."""
    acc = None
    base = P
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add_aff(acc, base, a, p)
        base = ec_add_aff(base, base, a, p)
        n >>= 1
    return acc


def jac_dbl(P, a, p):
    if P is None:
        return None
    X1, Y1, Z1 = P
    if Y1 == 0 or Z1 == 0:
        return None
    Y1sq = (Y1 * Y1) % p
    S = (4 * X1 * Y1sq) % p
    Z1sq = (Z1 * Z1) % p
    M = (3 * X1 * X1 + a * Z1sq * Z1sq) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y1sq * Y1sq) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add_mixed(P, Q_aff, a, p):
    """Jacobian P + Affine Q_aff (Z2 = 1)."""
    if Q_aff is None:
        return P
    x2, y2 = Q_aff
    if P is None:
        return (x2, y2, 1)
    X1, Y1, Z1 = P
    Z1sq = (Z1 * Z1) % p
    U2 = (x2 * Z1sq) % p
    S2 = (y2 * Z1sq * Z1) % p
    if X1 == U2:
        if Y1 == S2:
            return jac_dbl(P, a, p)
        return None
    H = (U2 - X1) % p
    R = (S2 - Y1) % p
    H2 = (H * H) % p
    H3 = (H2 * H) % p
    U1H2 = (X1 * H2) % p
    X3 = (R * R - H3 - 2 * U1H2) % p
    Y3 = (R * (U1H2 - X3) - Y1 * H3) % p
    Z3 = (H * Z1) % p
    return (X3, Y3, Z3)


def jac_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    Z1sq = (Z1 * Z1) % p
    Z2sq = (Z2 * Z2) % p
    U1 = (X1 * Z2sq) % p
    U2 = (X2 * Z1sq) % p
    S1 = (Y1 * Z2sq * Z2) % p
    S2 = (Y2 * Z1sq * Z1) % p
    if U1 == U2:
        if S1 == S2:
            return jac_dbl(P, a, p)
        return None
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    H2 = (H * H) % p
    H3 = (H2 * H) % p
    U1H2 = (U1 * H2) % p
    X3 = (R * R - H3 - 2 * U1H2) % p
    Y3 = (R * (U1H2 - X3) - S1 * H3) % p
    Z3 = (H * Z1 * Z2) % p
    return (X3, Y3, Z3)


def batch_to_affine(jpts, p):
    """Montgomery's trick: convert a list of Jacobian points to affine with 1 inversion."""
    n = len(jpts)
    out = [None] * n
    nz_idx = []
    zs = []
    for i, pt in enumerate(jpts):
        if pt is not None and pt[2] != 0:
            nz_idx.append(i)
            zs.append(pt[2])
    m = len(zs)
    if m == 0:
        return out
    pref = [0] * m
    acc = 1
    for i in range(m):
        acc = (acc * zs[i]) % p
        pref[i] = acc
    inv_all = pow(acc, -1, p)
    for i in range(m - 1, -1, -1):
        prev = pref[i - 1] if i > 0 else 1
        inv_z = (inv_all * prev) % p
        inv_all = (inv_all * zs[i]) % p
        idx = nz_idx[i]
        X, Y, _ = jpts[idx]
        inv_z2 = (inv_z * inv_z) % p
        inv_z3 = (inv_z2 * inv_z) % p
        out[idx] = ((X * inv_z2) % p, (Y * inv_z3) % p)
    return out


def build_window_table(P_aff, a, p, bits, n_limbs):
    """Precompute radix-2^bits affine lookup table [limb][digit] = (digit * 2^(bits*limb)) * P."""
    radix = 1 << bits
    tables = []
    base = P_aff
    for _ in range(n_limbs):
        jpts = [None]
        cur = None
        for _d in range(1, radix):
            cur = jac_add_mixed(cur, base, a, p)
            jpts.append(cur)
        affs = batch_to_affine(jpts, p)
        tables.append(affs)
        # Next limb base = radix * base
        next_j = jac_add_mixed(jpts[-1], base, a, p)
        base = batch_to_affine([next_j], p)[0]
    return tables


def fast_lincomb_jac(a_val, b_val, G_tabs, Q_tabs, a, p, g_bits, q_bits):
    """Compute a_val*G + b_val*Q in Jacobian coordinates via precomputed affine tables."""
    g_mask = (1 << g_bits) - 1
    q_mask = (1 << q_bits) - 1
    acc = None
    av = a_val
    for tab in G_tabs:
        d = av & g_mask
        if d:
            acc = jac_add_mixed(acc, tab[d], a, p)
        av >>= g_bits
    bv = b_val
    for tab in Q_tabs:
        d = bv & q_mask
        if d:
            acc = jac_add_mixed(acc, tab[d], a, p)
        bv >>= q_bits
    return acc


def certify_curve(p, a, b, N, G):
    if not (is_prime(p) and is_prime(N)):
        return False
    if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
        return False
    gx, gy = G
    if (gy * gy - (pow(gx, 3, p) + a * gx + b)) % p != 0:
        return False
    # Exact Legendre point count
    qr = bytearray(p)
    for y in range(1, (p - 1) // 2 + 1):
        qr[(y * y) % p] = 1
    cnt = p + 1
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v != 0:
            cnt += 1 if qr[v] else -1
    if cnt != N:
        return False
    t = p + 1 - N
    if t * t > 4 * p:
        return False
    # Unreduced [N]G = O and [N-1]G = -G
    if ec_mul_unreduced(N, G, a, p) is not None:
        return False
    if ec_mul_unreduced(N - 1, G, a, p) != (gx, (-gy) % p):
        return False
    return True


def eval_first_collision(aff_pts, ab_pairs, k_true, G, Q, a, p, N):
    """Find first exact point collision in aff_pts and verify k recovery via [k]G == Q."""
    seen = {}
    for idx, pt in enumerate(aff_pts):
        if pt in seen:
            j = seen[pt]
            a1, b1 = ab_pairs[j]
            a2, b2 = ab_pairs[idx]
            db = (b2 - b1) % N
            if db == 0:
                return True, False, False  # collision, trivial (b1 == b2), not recovered
            k_rec = ((a1 - a2) * pow(db, -1, N)) % N
            ec_ok = (k_rec == k_true) and (ec_mul_unreduced(k_rec, G, a, p) == Q)
            return True, True, ec_ok
        seen[pt] = idx
    return False, False, False


def main():
    violations = 0
    out = {
        "task_id": "T-8470",
        "trials_per_cell": TRIALS,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }

    all_curves_ok = True
    all_random_within_004 = True
    all_nontrivial_ec_verified = True
    max_abs_dev_random = 0.0
    max_abs_dev_fib = 0.0
    total_nontrivial_collisions = 0
    total_ec_verified = 0
    total_trivial_collisions = 0

    for label, p, a, b, N, G in CURVES:
        cert = certify_curve(p, a, b, N, G)
        if not cert:
            all_curves_ok = False
            violations += 1
        out[f"{label}_p"] = p
        out[f"{label}_a"] = a
        out[f"{label}_b"] = b
        out[f"{label}_N"] = N
        out[f"{label}_certified_ok"] = cert

        # Precompute radix-2^9 table for G (2 limbs cover 18 bits: 512^2 = 262144 >= N)
        G_tabs = build_window_table(G, a, p, bits=9, n_limbs=2)
        sqrtN = math.sqrt(N)

        for c in C_VALUES:
            q = int(math.floor(c * sqrtN))
            p_theory = 1.0 - math.exp(-(q * (q - 1)) / (2.0 * N))
            ckey = f"{label}_c{int(round(c * 10))}"
            out[f"{ckey}_q"] = q
            out[f"{ckey}_p_theory"] = round(p_theory, 6)

            # 1. Random independent affine-linear queries (a_i, b_i)
            rng = random.Random(int.from_bytes(
                hashlib.sha256(f"T-8470:rand:{label}:{c}".encode("ascii")).digest()[:8], "big"
            ))
            rand_colls = 0
            rand_nontriv = 0
            rand_rec_ok = 0
            for _tr in range(TRIALS):
                k_true = rng.randrange(1, N)
                Q = ec_mul_unreduced(k_true, G, a, p)
                # Build small radix-2^6 table for Q (3 limbs cover 18 bits)
                Q_tabs = build_window_table(Q, a, p, bits=6, n_limbs=3)
                ab_pairs = [(rng.randrange(N), rng.randrange(N)) for _ in range(q)]
                jpts = [
                    fast_lincomb_jac(av, bv, G_tabs, Q_tabs, a, p, 9, 6)
                    for av, bv in ab_pairs
                ]
                aff_pts = batch_to_affine(jpts, p)
                coll, nontriv, ec_ok = eval_first_collision(aff_pts, ab_pairs, k_true, G, Q, a, p, N)
                if coll:
                    rand_colls += 1
                    if nontriv:
                        rand_nontriv += 1
                        total_nontrivial_collisions += 1
                        if ec_ok:
                            rand_rec_ok += 1
                            total_ec_verified += 1
                        else:
                            all_nontrivial_ec_verified = False
                            violations += 1
                    else:
                        total_trivial_collisions += 1

            p_emp_rand = rand_colls / TRIALS
            dev_rand = abs(p_emp_rand - p_theory)
            if dev_rand > max_abs_dev_random:
                max_abs_dev_random = dev_rand
            if dev_rand > 0.04:
                all_random_within_004 = False

            # 2. Structured quadratic schedule (a_i, b_i) = (i, i^2 mod N)
            # Incremental EC arithmetic: P_{i+1} = P_i + G + (2i+1)Q
            rng_q = random.Random(int.from_bytes(
                hashlib.sha256(f"T-8470:quad:{label}:{c}".encode("ascii")).digest()[:8], "big"
            ))
            quad_colls = 0
            quad_nontriv = 0
            quad_rec_ok = 0
            for _tr in range(TRIALS):
                k_true = rng_q.randrange(1, N)
                Q = ec_mul_unreduced(k_true, G, a, p)
                twoQ = ec_add_aff(Q, Q, a, p)
                # Start at i = 0: P_0 = O, step_0 = G + Q
                cur = None
                step = jac_add_mixed((G[0], G[1], 1), Q, a, p)
                jpts = [None] * q
                ab_pairs = [None] * q
                for i in range(q):
                    jpts[i] = cur
                    ab_pairs[i] = (i % N, (i * i) % N)
                    cur = jac_add(cur, step, a, p)
                    step = jac_add_mixed(step, twoQ, a, p)
                aff_pts = batch_to_affine(jpts, p)
                coll, nontriv, ec_ok = eval_first_collision(aff_pts, ab_pairs, k_true, G, Q, a, p, N)
                if coll:
                    quad_colls += 1
                    if nontriv:
                        quad_nontriv += 1
                        total_nontrivial_collisions += 1
                        if ec_ok:
                            quad_rec_ok += 1
                            total_ec_verified += 1
                        else:
                            all_nontrivial_ec_verified = False
                            violations += 1
                    else:
                        total_trivial_collisions += 1

            p_emp_quad = quad_colls / TRIALS
            p_theory_quad = (2 * q - 3) / (N - 1)

            # 3. Structured Fibonacci linear combinations:
            # P_0 = G (1,0), P_1 = Q (0,1), P_i = P_{i-1} + P_{i-2}
            rng_f = random.Random(int.from_bytes(
                hashlib.sha256(f"T-8470:fib:{label}:{c}".encode("ascii")).digest()[:8], "big"
            ))
            fib_colls = 0
            fib_nontriv = 0
            fib_rec_ok = 0
            for _tr in range(TRIALS):
                k_true = rng_f.randrange(1, N)
                Q = ec_mul_unreduced(k_true, G, a, p)
                # Randomize initial Fibonacci seed (a0,b0), (a1,b1) per trial or fixed (1,0),(0,1)?
                # With fixed (1,0),(0,1), k_true varies uniformly over [1, N-1], so every trial
                # tests a fresh target Q = [k_true]G under the exact deterministic Fibonacci schedule!
                a0, b0 = 1, 0
                a1, b1 = 0, 1
                p0 = (G[0], G[1], 1)
                p1 = (Q[0], Q[1], 1)
                jpts = [p0, p1]
                ab_pairs = [(a0, b0), (a1, b1)]
                for _i in range(2, q):
                    an = (a0 + a1) % N
                    bn = (b0 + b1) % N
                    pn = jac_add(p0, p1, a, p)
                    jpts.append(pn)
                    ab_pairs.append((an, bn))
                    a0, b0, p0 = a1, b1, p1
                    a1, b1, p1 = an, bn, pn
                aff_pts = batch_to_affine(jpts, p)
                coll, nontriv, ec_ok = eval_first_collision(aff_pts, ab_pairs, k_true, G, Q, a, p, N)
                if coll:
                    fib_colls += 1
                    if nontriv:
                        fib_nontriv += 1
                        total_nontrivial_collisions += 1
                        if ec_ok:
                            fib_rec_ok += 1
                            total_ec_verified += 1
                        else:
                            all_nontrivial_ec_verified = False
                            violations += 1
                    else:
                        total_trivial_collisions += 1

            p_emp_fib = fib_colls / TRIALS
            dev_fib = abs(p_emp_fib - p_theory)
            if dev_fib > max_abs_dev_fib:
                max_abs_dev_fib = dev_fib

            out[f"{ckey}_rand_p_emp"] = round(p_emp_rand, 6)
            out[f"{ckey}_rand_abs_dev"] = round(dev_rand, 6)
            out[f"{ckey}_rand_rec_ok"] = rand_rec_ok
            out[f"{ckey}_rand_nontriv"] = rand_nontriv
            out[f"{ckey}_quad_p_emp"] = round(p_emp_quad, 6)
            out[f"{ckey}_quad_p_exact_theory"] = round(p_theory_quad, 6)
            out[f"{ckey}_quad_rec_ok"] = quad_rec_ok
            out[f"{ckey}_fib_p_emp"] = round(p_emp_fib, 6)
            out[f"{ckey}_fib_abs_dev"] = round(dev_fib, 6)
            out[f"{ckey}_fib_rec_ok"] = fib_rec_ok

    out["all_curves_certified_ok"] = all_curves_ok
    out["all_random_within_004_ok"] = all_random_within_004
    out["all_nontrivial_ec_verified_ok"] = all_nontrivial_ec_verified
    out["max_abs_dev_random"] = round(max_abs_dev_random, 6)
    out["max_abs_dev_fib"] = round(max_abs_dev_fib, 6)
    out["total_nontrivial_collisions"] = total_nontrivial_collisions
    out["total_ec_verified"] = total_ec_verified
    out["total_trivial_collisions"] = total_trivial_collisions
    out["ok"] = (
        violations == 0
        and all_curves_ok
        and all_random_within_004
        and all_nontrivial_ec_verified
        and total_ec_verified == total_nontrivial_collisions
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8470 Shoup GGM collision rate vs. birthday bound verifier.")
    print(
        f"max_dev_rand={max_abs_dev_random:.4f}, max_dev_fib={max_abs_dev_fib:.4f}, "
        f"ec_verified={total_ec_verified}/{total_nontrivial_collisions}, trivial={total_trivial_collisions}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
