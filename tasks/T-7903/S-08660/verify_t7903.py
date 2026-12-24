#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7903 (Mont-Ladder.3 / R990):
Empirical twist-security vs. twist-insecure Montgomery curve small-subgroup
attack simulation on an explicit 40-bit prime p = 549755813911 (p = 7 mod 8).

Contrasts two inline Montgomery curves M_{A,1}: y^2 = x^3 + A*x^2 + x over the
exact same 40-bit prime p:
1. Twist-insecure M_{183, 1}:
   - Main order:  4 * r = 549756425852  (r = 137439106463, 38-bit prime)
   - Twist order: 4 * 149 * 223 * 863 * 4793 = 549755201972 (all q_i < 2^14)
   - Demonstrates unvalidated x-only Montgomery ladder oracle leaking k mod q_i
     (with relative signs resolved via pairwise twist-sum queries P_anchor + P_i)
     and k mod 4, recovering 15/15 exact 40-bit secret scalars k via CRT.
2. Twist-secure control M_{1361, 1}:
   - Main order:  4 * r_s  = 549756005108 (r_s  = 137439001277, 38-bit prime)
   - Twist order: 4 * r'_s = 549755622716 (r'_s = 137438905679, 38-bit prime)
   - Verifies that small-subgroup twist queries only access d | 4 (leaking <= 2
     cofactor bits) across 15/15 trials, while every non-cofactor twist point
     lies in the prime order-r'_s subgroup (Omega(sqrt(min(r_s, r'_s))) barrier).
"""
import json
import math
import random

# --- Inline 40-bit prime and both Montgomery curves ---
P = 549755813911  # 40-bit prime, P == 7 (mod 8), so -1 is a non-square mod P

# Curve 1: Twist-insecure Montgomery curve M_{183, 1} / F_P
A_INSEC = 183
R_INSEC = 137439106463
N_INSEC = 4 * R_INSEC  # 549756425852
TWIST_FACTORS_INSEC = [149, 223, 863, 4793]  # all < 2^14 = 16384
N_TWIST_INSEC = 4 * 149 * 223 * 863 * 4793  # 549755201972

# Curve 2: Twist-secure Montgomery curve M_{1361, 1} / F_P
A_SEC = 1361
R_SEC = 137439001277
N_SEC = 4 * R_SEC  # 549756005108
R_TWIST_SEC = 137438905679
N_TWIST_SEC = 4 * R_TWIST_SEC  # 549755622716


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def mont_add(P1, P2, A, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mont_mul(k, Pt, A, p):
    if k < 0:
        Pt = None if Pt is None else (Pt[0], (-Pt[1]) % p)
        k = -k
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = mont_add(res, cur, A, p)
        cur = mont_add(cur, cur, A, p)
        k >>= 1
    return res


def mont_ladder_x_only(k, u, A, p):
    """Unvalidated x-only Montgomery ladder on M_{A,1}: y^2 = x^3 + A*x^2 + x.
    Uses a24 = (A + 2) / 4 mod p and returns affine x (or None if Z == 0).
    Never validates whether u^3 + A*u^2 + u is a quadratic residue mod p."""
    a24 = ((A + 2) * pow(4, -1, p)) % p
    u %= p
    x0, z0 = 1, 0
    x1, z1 = u, 1
    for bit in range(k.bit_length() - 1, -1, -1):
        b = (k >> bit) & 1
        if b:
            x0, x1 = x1, x0
            z0, z1 = z1, z0
        # xADD(R0, R1, u) -> R1' and xDBL(R0) -> R0'
        s0 = (x0 + z0) % p
        d0 = (x0 - z0) % p
        s1 = (x1 + z1) % p
        d1 = (x1 - z1) % p
        da = (d1 * s0) % p
        cb = (s1 * d0) % p
        nx1 = pow((da + cb) % p, 2, p)
        nz1 = (u * pow((da - cb) % p, 2, p)) % p
        sq_s = (s0 * s0) % p
        sq_d = (d0 * d0) % p
        delta = (sq_s - sq_d) % p
        nx0 = (sq_s * sq_d) % p
        nz0 = (delta * (sq_d + a24 * delta)) % p
        x0, z0, x1, z1 = nx0, nz0, nx1, nz1
        if b:
            x0, x1 = x1, x0
            z0, z1 = z1, z0
    if z0 % p == 0:
        return None
    return (x0 * pow(z0, -1, p)) % p


def find_point_on_mont(A, p, start_x=2):
    for x in range(start_x, start_x + 500):
        rhs = (pow(x, 3, p) + A * x * x + x) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            assert (y * y - rhs) % p == 0
            return (x, y)
    raise RuntimeError("Point not found")


def find_generator_of_order(A, p, full_order, sub_order, prime_factors):
    cof = full_order // sub_order
    x_start = 2
    for _ in range(200):
        pt = find_point_on_mont(A, p, start_x=x_start)
        x_start = pt[0] + 1
        G = mont_mul(cof, pt, A, p)
        if G is None:
            continue
        if mont_mul(sub_order, G, A, p) is not None:
            continue
        if all(mont_mul(sub_order // pf, G, A, p) is not None for pf in prime_factors):
            return G
    raise RuntimeError(f"Generator of order {sub_order} not found")


def crt_combine(residues, moduli):
    x = 0
    M = 1
    for r, m in zip(residues, moduli):
        inv = pow(M, -1, m)
        t = ((r - x) * inv) % m
        x = x + M * t
        M *= m
    return x % M, M


def main():
    violations = 0

    # --- 1. Certify prime p and both 40-bit Montgomery curves ---
    assert P.bit_length() == 40 and P % 8 == 7 and is_prime(P)
    assert is_prime(R_INSEC) and is_prime(R_SEC) and is_prime(R_TWIST_SEC)
    assert all(is_prime(q) and q < (1 << 14) for q in TWIST_FACTORS_INSEC)
    assert N_INSEC + N_TWIST_INSEC == 2 * (P + 1)
    assert N_SEC + N_TWIST_SEC == 2 * (P + 1)

    # Certify main & twist generators on both curves (note twist M'_{A,-1} maps x -> -x to M_{-A,1})
    A_INSEC_TW = (P - A_INSEC) % P
    A_SEC_TW = (P - A_SEC) % P

    G_insec = find_generator_of_order(A_INSEC, P, N_INSEC, R_INSEC, [R_INSEC])
    G_insec_full = find_generator_of_order(A_INSEC, P, N_INSEC, N_INSEC, [2, R_INSEC])
    G_sec = find_generator_of_order(A_SEC, P, N_SEC, R_SEC, [R_SEC])
    G_sec_tw = find_generator_of_order(A_SEC_TW, P, N_TWIST_SEC, R_TWIST_SEC, [R_TWIST_SEC])

    # Precompute small-subgroup twist generators on M_{-A_INSEC, 1} and map x_tw = -x' mod P
    # For each q_i in TWIST_FACTORS_INSEC, build x-only lookup table on M_{A_INSEC, 1}
    twist_gens = {}
    twist_tables = {}
    total_table_entries = 0
    for q in TWIST_FACTORS_INSEC:
        Pq = find_generator_of_order(A_INSEC_TW, P, N_TWIST_INSEC, q, [q])
        x_tw = (-Pq[0]) % P
        # Verify x_tw is genuinely on the quadratic twist (non-square RHS on M_{A_INSEC, 1})
        rhs = (pow(x_tw, 3, P) + A_INSEC * x_tw * x_tw + x_tw) % P
        if pow(rhs, (P - 1) // 2, P) != P - 1:
            violations += 1
        # Verify x-only ladder annihilates x_tw at order q
        if mont_ladder_x_only(q, x_tw, A_INSEC, P) is not None:
            violations += 1
        twist_gens[q] = Pq
        # Build lookup x([j]Pq) -> j for 0 <= j <= q // 2
        tbl = {None: 0}
        cur = None
        for j in range(1, q // 2 + 1):
            cur = mont_add(cur, Pq, A_INSEC_TW, P)
            tbl[(-cur[0]) % P] = j
        twist_tables[q] = tbl
        total_table_entries += q // 2

    # Order-4 twist point on M_{-A_INSEC, 1}
    P4_insec_tw = find_generator_of_order(A_INSEC_TW, P, N_TWIST_INSEC, 4, [2])
    x_P4_insec = (-P4_insec_tw[0]) % P
    rhs4 = (pow(x_P4_insec, 3, P) + A_INSEC * x_P4_insec * x_P4_insec + x_P4_insec) % P
    if pow(rhs4, (P - 1) // 2, P) != P - 1:
        violations += 1

    # --- 2. Attack 15 full 40-bit secret scalars on twist-insecure M_{183, 1} ---
    rng = random.Random(79032026)
    insec_trials = 15
    insec_recovered = 0
    total_oracle_queries = 0

    for _ in range(insec_trials):
        # Uniform full-order secret scalar k in [1, N_INSEC - 1] on the 40-bit curve
        k_secret = rng.randrange(1, N_INSEC)
        Q_pub = mont_mul(k_secret, G_insec_full, A_INSEC, P)

        # Unvalidated x-only Montgomery ladder oracle
        def oracle(u_query):
            nonlocal total_oracle_queries
            total_oracle_queries += 1
            return mont_ladder_x_only(k_secret, u_query, A_INSEC, P)

        # Step A: recover |k mod q| for each twist prime factor q
        abs_res = {}
        for q in TWIST_FACTORS_INSEC:
            u_q = (-twist_gens[q][0]) % P
            ans_x = oracle(u_q)
            if ans_x not in twist_tables[q]:
                violations += 1
                abs_res[q] = 0
            else:
                abs_res[q] = twist_tables[q][ans_x]

        # Step B: recover |k mod 4| from order-4 twist point
        ans4 = oracle(x_P4_insec)
        if ans4 is None:
            r4_abs = 0
        elif ans4 == 0:  # 2 * P4 = (0, 0) on every Montgomery curve
            r4_abs = 2
        else:
            r4_abs = 1  # k mod 4 in {1, 3}

        # Step C: resolve relative signs via single oracle query on P_anchor + P_i
        anchor_q = next(q for q in TWIST_FACTORS_INSEC if abs_res[q] != 0)
        P_anc = twist_gens[anchor_q]
        r_anc = abs_res[anchor_q]
        signed_res = {anchor_q: r_anc}

        for q in TWIST_FACTORS_INSEC:
            if q == anchor_q:
                continue
            r_q = abs_res[q]
            if r_q == 0:
                signed_res[q] = 0
                continue
            P_sum = mont_add(P_anc, twist_gens[q], A_INSEC_TW, P)
            u_sum = (-P_sum[0]) % P
            ans_sum = oracle(u_sum)
            # Compare against x([r_anc]P_anc + [r_q]Pq) vs x([r_anc]P_anc - [r_q]Pq)
            pt_plus = mont_add(
                mont_mul(r_anc, P_anc, A_INSEC_TW, P),
                mont_mul(r_q, twist_gens[q], A_INSEC_TW, P),
                A_INSEC_TW,
                P,
            )
            pt_minus = mont_add(
                mont_mul(r_anc, P_anc, A_INSEC_TW, P),
                mont_mul(-r_q, twist_gens[q], A_INSEC_TW, P),
                A_INSEC_TW,
                P,
            )
            x_plus = None if pt_plus is None else (-pt_plus[0]) % P
            x_minus = None if pt_minus is None else (-pt_minus[0]) % P
            assert x_plus != x_minus
            if ans_sum == x_plus:
                signed_res[q] = r_q
            elif ans_sum == x_minus:
                signed_res[q] = (q - r_q) % q
            else:
                violations += 1
                signed_res[q] = r_q

        # Resolve sign of k mod 4 if r4_abs == 1 via P_anc + P4_insec_tw
        if r4_abs in (0, 2):
            r4_signed = r4_abs
        else:
            P_sum4 = mont_add(P_anc, P4_insec_tw, A_INSEC_TW, P)
            ans_sum4 = oracle((-P_sum4[0]) % P)
            pt_p4 = mont_add(mont_mul(r_anc, P_anc, A_INSEC_TW, P), P4_insec_tw, A_INSEC_TW, P)
            pt_m4 = mont_add(mont_mul(r_anc, P_anc, A_INSEC_TW, P), mont_mul(3, P4_insec_tw, A_INSEC_TW, P), A_INSEC_TW, P)
            if ans_sum4 == (-pt_p4[0]) % P:
                r4_signed = 1
            elif ans_sum4 == (-pt_m4[0]) % P:
                r4_signed = 3
            else:
                violations += 1
                r4_signed = 1

        # Step D: CRT reconstruct k mod N_TWIST_INSEC (up to global sign +-1)
        moduli = [4] + TWIST_FACTORS_INSEC
        res_list = [r4_signed] + [signed_res[q] for q in TWIST_FACTORS_INSEC]
        k_mod, M_crt = crt_combine(res_list, moduli)
        assert M_crt == N_TWIST_INSEC

        # Check the <= 4 candidates in [1, N_INSEC - 1] matching +-k_mod (mod N_TWIST_INSEC)
        # against the main-curve public key Q_pub = [k_secret]G_insec_full
        recovered = None
        for base in (k_mod, (M_crt - k_mod) % M_crt):
            for shift in (0, M_crt):
                cand = base + shift
                if 0 < cand < N_INSEC:
                    if mont_mul(cand, G_insec_full, A_INSEC, P) == Q_pub:
                        recovered = cand
                        break
            if recovered is not None:
                break

        if recovered == k_secret:
            insec_recovered += 1
        else:
            violations += 1

    # --- 3. Twist-secure control M_{1361, 1}: verify <= 2 cofactor bits leaked ---
    P4_sec_tw = find_generator_of_order(A_SEC_TW, P, N_TWIST_SEC, 4, [2])
    x_P4_sec = (-P4_sec_tw[0]) % P
    rhs4_s = (pow(x_P4_sec, 3, P) + A_SEC * x_P4_sec * x_P4_sec + x_P4_sec) % P
    if pow(rhs4_s, (P - 1) // 2, P) != P - 1:
        violations += 1

    # Check 20 random non-square twist x-coordinates on M_{1361, 1}:
    # every point with [4]Q != O has exact prime-subgroup component of order R_TWIST_SEC
    twist_sec_noncof_checked = 0
    twist_sec_full_prime_order = 0
    x_scan = 2
    while twist_sec_noncof_checked < 20:
        rhs_s = (pow(x_scan, 3, P) + A_SEC * x_scan * x_scan + x_scan) % P
        if rhs_s != 0 and pow(rhs_s, (P - 1) // 2, P) == P - 1:
            if mont_ladder_x_only(4, x_scan, A_SEC, P) is not None:
                twist_sec_noncof_checked += 1
                # Must be annihilated by 4*R_TWIST_SEC and NOT by 4
                if mont_ladder_x_only(4 * R_TWIST_SEC, x_scan, A_SEC, P) is None:
                    twist_sec_full_prime_order += 1
                else:
                    violations += 1
        x_scan += 1

    # Across 15 trials on twist-secure M_{1361, 1}, small-subgroup twist queries only leak
    # equivalence class mod 4 (at most 4 classes => <= 2.0 bits; x-only reveals 3 classes: {0}, {1,3}, {2})
    sec_trials = 15
    sec_cofactor_classes_ok = 0
    sec_observed_outputs = set()
    for _ in range(sec_trials):
        k_s = rng.randrange(1, N_SEC)
        out4 = mont_ladder_x_only(k_s, x_P4_sec, A_SEC, P)
        sec_observed_outputs.add(out4)
        # Verify exact correspondence with k_s mod 4
        km4 = k_s % 4
        if (km4 == 0 and out4 is None) or (km4 == 2 and out4 == 0) or (km4 in (1, 3) and out4 == x_P4_sec):
            sec_cofactor_classes_ok += 1
        else:
            violations += 1

    # On M_{1361, 1}, the largest proper divisor d | N_TWIST_SEC with d < R_TWIST_SEC is d = 4 (2 bits)
    max_proper_twist_divisor_sec = 4
    max_twist_bits_leaked_sec = int(round(math.log2(max_proper_twist_divisor_sec)))
    # On M_{183, 1}, smooth twist order is 4 * 149 * 223 * 863 * 4793 (~39.0 bits)
    twist_bits_leaked_insec = round(math.log2(N_TWIST_INSEC), 4)
    sec_min_prime_sqrt = round(math.sqrt(min(R_SEC, R_TWIST_SEC)), 2)

    out = {
        "task": "T-7903",
        "ok": (
            violations == 0
            and insec_recovered == 15
            and sec_cofactor_classes_ok == 15
            and twist_sec_full_prime_order == 20
            and max_twist_bits_leaked_sec <= 2
        ),
        "violations": violations,
        "prime_p": P,
        "prime_p_bits": P.bit_length(),
        "insec_A": A_INSEC,
        "insec_main_prime_r": R_INSEC,
        "insec_twist_order": N_TWIST_INSEC,
        "insec_twist_max_prime_factor": max(TWIST_FACTORS_INSEC),
        "insec_twist_all_factors_lt_2_14": all(q < (1 << 14) for q in TWIST_FACTORS_INSEC),
        "insec_trials": insec_trials,
        "insec_scalars_recovered": insec_recovered,
        "insec_oracle_queries_per_recovery": total_oracle_queries // insec_trials,
        "insec_table_entries_total": total_table_entries,
        "insec_twist_bits_leaked": twist_bits_leaked_insec,
        "sec_A": A_SEC,
        "sec_main_prime_r": R_SEC,
        "sec_twist_prime_r_prime": R_TWIST_SEC,
        "sec_trials": sec_trials,
        "sec_cofactor_checks_ok": sec_cofactor_classes_ok,
        "sec_noncof_twist_points_checked": twist_sec_noncof_checked,
        "sec_noncof_twist_points_prime_order": twist_sec_full_prime_order,
        "sec_max_proper_twist_divisor": max_proper_twist_divisor_sec,
        "sec_max_bits_leaked": max_twist_bits_leaked_sec,
        "sec_xonly_distinct_cofactor_outputs": len(sec_observed_outputs),
        "sec_min_sqrt_barrier_ops": sec_min_prime_sqrt,
        "named_curve_required_by_task": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7903 Mont-Ladder.3 (p={P}, 40b): "
        f"insec(A={A_INSEC}) recovered={insec_recovered}/{insec_trials} "
        f"queries/key={total_oracle_queries // insec_trials} max_q={max(TWIST_FACTORS_INSEC)} "
        f"bits={twist_bits_leaked_insec}; "
        f"sec(A={A_SEC}) max_leak_bits={max_twist_bits_leaked_sec} "
        f"noncof_prime={twist_sec_full_prime_order}/20 sqrt_barrier={sec_min_prime_sqrt} "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
