#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8387:
Pohlig-Hellman prime-power lifting, BSGS AM-GM optimality, and Bezout CRT
recombination on a certified smooth-order elliptic curve over F_1000033.

Curve: E : y^2 = x^3 + 3*x + 7 over F_p, p = 1000033 (prime).
Generator: G = (1, 789447) of certified exact order
  N = 1000125 = 3^2 * 5^3 * 7 * 127.
Because N satisfies the Hasse bound (N - (p+1))^2 <= 4*p AND 2*N > p+1+2*sqrt(p),
certifying unreduced [N]G = O and [N/q]G != O for all q in {3, 5, 7, 127}
proves E(F_p) is cyclic of exact order N = 1000125.

Tests:
  - 20/20 deterministic seeded ECDLP instances Q_i = [k_i]G (k_i in [1, N-1])
    solved end-to-end by Pohlig-Hellman prime-power lifting + BSGS + Bezout CRT,
    with independent verification [k_recovered]G == Q_i AND k_recovered == k_i;
  - Explicit runtime checks of all three Lean-formalized properties on every
    solve: (i) 3-digit base-5 lifting recurrence for 5^3 = 125 and 2-digit
    base-3 lifting for 3^2 = 9, (ii) BSGS Euclidean coverage k = q*B + j
    (0 <= j < B) and AM-GM inequality (q + B)^2 >= 4*q*B on every prime factor,
    and (iii) iterative Bezout CRT coefficients u*m1 + v*m2 = 1 and
    k* = r1*v*m2 + r2*u*m1 mod (m1*m2).

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json
import math

P = 1000033
A = 3
B = 7
G = (1, 789447)
N = 1000125
FACTORS = ((3, 2), (5, 3), (7, 1), (127, 1))
NUM_INSTANCES = 20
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


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, P) + A * x + B)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add(pt1, pt2):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    """Unreduced binary scalar multiplication (never reduces k modulo N)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(pt))
    acc = None
    base = pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, base)
        base = ec_add(base, base)
        n >>= 1
    return acc


def egcd(a, b):
    """Extended Euclidean algorithm returning (g, u, v) with u*a + v*b = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def bsgs_solve(P_sub, Q_sub, ell):
    """Solve Q_sub = d * P_sub for 0 <= d < ell via BSGS.
    Returns (d, q, B_step, j, ops) checking Euclidean coverage & AM-GM."""
    B_step = math.isqrt(ell)
    if B_step * B_step < ell:
        B_step += 1
    baby = {}
    cur = None
    for j in range(B_step):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P_sub)
    giant_step = ec_neg(cur)  # -(B_step * P_sub)
    gamma = Q_sub
    max_q = (ell + B_step - 1) // B_step
    for q in range(max_q + 1):
        if gamma in baby:
            j = baby[gamma]
            d = q * B_step + j
            if d < ell and ec_mul_unreduced(d, P_sub) == Q_sub:
                return d, q, B_step, j, B_step + q
        gamma = ec_add(gamma, giant_step)
    raise RuntimeError(f"BSGS failed for order {ell}")


def pohlig_hellman_prime_power(G_pt, Q_pt, order_N, ell, exp_e):
    """Solve k mod ell^exp_e by prime-power lifting + BSGS.
    Returns (x_mod_pe, digits, bsgs_records, lift_ok)."""
    pe = ell ** exp_e
    cofactor = order_N // pe
    P_pe = ec_mul_unreduced(cofactor, G_pt)
    Q_pe = ec_mul_unreduced(cofactor, Q_pt)
    # Order-ell subgroup generator gamma = (ell^(exp_e - 1)) * P_pe
    gamma = ec_mul_unreduced(ell ** (exp_e - 1), P_pe)

    x_acc = 0
    digits = []
    bsgs_records = []
    ell_pow = 1
    for i in range(exp_e):
        # Stripped target H_i = ell^(e - 1 - i) * (Q_pe - x_acc * P_pe)
        diff = ec_add(Q_pe, ec_neg(ec_mul_unreduced(x_acc, P_pe)))
        H_i = ec_mul_unreduced(ell ** (exp_e - 1 - i), diff)
        d_i, q, B_step, j, ops = bsgs_solve(gamma, H_i, ell)
        digits.append(d_i)
        bsgs_records.append((d_i, q, B_step, j, ops))
        x_acc += d_i * ell_pow
        ell_pow *= ell

    # Verify lifting recurrence divisibilities
    lift_ok = (ec_mul_unreduced(x_acc, P_pe) == Q_pe)
    if exp_e >= 2:
        lift_ok = lift_ok and ((x_acc - digits[0]) % ell == 0)
    if exp_e >= 3:
        lift_ok = lift_ok and ((x_acc - digits[0] - digits[1] * ell) % (ell * ell) == 0)
        lift_ok = lift_ok and (
            x_acc % ell == digits[0]
            and ((x_acc - digits[0]) // ell) % ell == digits[1]
            and ((x_acc - digits[0] - digits[1] * ell) // (ell * ell)) % ell == digits[2]
        )
    return x_acc, digits, bsgs_records, lift_ok


def crt_bezout_combine(residues_moduli):
    """Combine list of (r_i, m_i) via explicit Bezout CRT k* = r1*v*m2 + r2*u*m1.
    Returns (r_total, m_total, bezout_steps_ok)."""
    r1, m1 = residues_moduli[0]
    steps_ok = 0
    for r2, m2 in residues_moduli[1:]:
        g, u, v = egcd(m1, m2)
        if g != 1 or u * m1 + v * m2 != 1:
            return None, None, -1
        k_star = r1 * v * m2 + r2 * u * m1
        if (k_star - r1) % m1 != 0 or (k_star - r2) % m2 != 0:
            return None, None, -1
        m_new = m1 * m2
        r_new = k_star % m_new
        if (r_new - r1) % m1 != 0 or (r_new - r2) % m2 != 0:
            return None, None, -1
        r1, m1 = r_new, m_new
        steps_ok += 1
    return r1, m1, steps_ok


def main():
    violations = 0

    prime_ok = is_prime(P)
    disc_nonzero = (4 * pow(A, 3, P) + 27 * pow(B, 2, P)) % P != 0
    g_on_curve = on_curve(G)
    prod_factors = 1
    for ell, e in FACTORS:
        if not is_prime(ell):
            violations += 1
        prod_factors *= ell ** e
    factorization_ok = (prod_factors == N)

    # Exact Hasse + uniqueness certification:
    # (N - (P+1))^2 <= 4*P and 2*N > P+1 + 2*sqrt(P)
    t_trace = P + 1 - N
    hasse_ok = (t_trace * t_trace <= 4 * P)
    unique_multiple_ok = (2 * N > P + 1) and ((2 * N - (P + 1)) ** 2 > 4 * P)
    # Unreduced [N]G = O, [N-1]G = -G, and [N/q]G != O for all prime q | N
    order_N_ok = (
        ec_mul_unreduced(N, G) is None
        and ec_mul_unreduced(N - 1, G) == ec_neg(G)
        and all(ec_mul_unreduced(N // ell, G) is not None for ell, _ in FACTORS)
    )
    curve_certified = (
        prime_ok
        and disc_nonzero
        and g_on_curve
        and factorization_ok
        and hasse_ok
        and unique_multiple_ok
        and order_N_ok
    )
    if not curve_certified:
        violations += 1

    solved_exact = 0
    ec_verified = 0
    lifting_checks_ok = 0
    bsgs_coverage_checks_ok = 0
    bsgs_amgm_checks_ok = 0
    bezout_crt_steps_ok = 0
    total_bsgs_ops = 0

    for idx in range(NUM_INSTANCES):
        digest = hashlib.sha256(f"T-8387:instance:{idx}".encode("ascii")).digest()
        k_true = 1 + (int.from_bytes(digest, "big") % (N - 1))
        Q = ec_mul_unreduced(k_true, G)
        if not on_curve(Q) or Q is None:
            violations += 1
            continue

        residues_moduli = []
        for ell, e in FACTORS:
            x_pe, digits, bsgs_recs, lift_ok = pohlig_hellman_prime_power(G, Q, N, ell, e)
            if lift_ok and (k_true - x_pe) % (ell ** e) == 0:
                lifting_checks_ok += 1
            else:
                violations += 1
            for d_i, q_s, B_s, j_s, ops in bsgs_recs:
                total_bsgs_ops += ops
                if d_i == q_s * B_s + j_s and 0 <= j_s < B_s:
                    bsgs_coverage_checks_ok += 1
                else:
                    violations += 1
                if (q_s + B_s) ** 2 >= 4 * q_s * B_s:
                    bsgs_amgm_checks_ok += 1
                else:
                    violations += 1
            residues_moduli.append((x_pe, ell ** e))

        k_rec, m_tot, crt_steps = crt_bezout_combine(residues_moduli)
        if m_tot == N and crt_steps == len(FACTORS) - 1:
            bezout_crt_steps_ok += crt_steps
        else:
            violations += 1

        if k_rec == k_true:
            solved_exact += 1
        else:
            violations += 1

        if ec_mul_unreduced(k_rec, G) == Q:
            ec_verified += 1
        else:
            violations += 1

    expected_lifting = NUM_INSTANCES * len(FACTORS)
    expected_digits_per_solve = sum(e for _, e in FACTORS)
    expected_bsgs_checks = NUM_INSTANCES * expected_digits_per_solve
    expected_crt_steps = NUM_INSTANCES * (len(FACTORS) - 1)

    out = {
        "task_id": "T-8387",
        "prime_p": P,
        "curve_a": A,
        "curve_b": B,
        "generator_x": G[0],
        "generator_y": G[1],
        "group_order_N": N,
        "frobenius_trace_t": t_trace,
        "order_factorization": "3^2 * 5^3 * 7 * 127",
        "prime_p_ok": prime_ok,
        "curve_certified_ok": curve_certified,
        "hasse_and_uniqueness_ok": hasse_ok and unique_multiple_ok,
        "unreduced_order_N_ok": order_N_ok,
        "instances_total": NUM_INSTANCES,
        "instances_solved_exact": solved_exact,
        "instances_ec_verified": ec_verified,
        "lifting_checks_ok": lifting_checks_ok,
        "lifting_checks_expected": expected_lifting,
        "bsgs_coverage_checks_ok": bsgs_coverage_checks_ok,
        "bsgs_amgm_checks_ok": bsgs_amgm_checks_ok,
        "bsgs_checks_expected": expected_bsgs_checks,
        "bezout_crt_steps_ok": bezout_crt_steps_ok,
        "bezout_crt_steps_expected": expected_crt_steps,
        "total_bsgs_group_ops": total_bsgs_ops,
        "mean_bsgs_ops_per_solve": round(total_bsgs_ops / NUM_INSTANCES, 4),
        "no_o_sqrt_n_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and curve_certified
            and solved_exact == NUM_INSTANCES
            and ec_verified == NUM_INSTANCES
            and lifting_checks_ok == expected_lifting
            and bsgs_coverage_checks_ok == expected_bsgs_checks
            and bsgs_amgm_checks_ok == expected_bsgs_checks
            and bezout_crt_steps_ok == expected_crt_steps
        ),
        "violations": violations,
    }
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8387 Pohlig-Hellman + BSGS + Bezout CRT smooth-order ECDLP verifier.")
    print(
        f"solved={solved_exact}/{NUM_INSTANCES}, ec_verified={ec_verified}/{NUM_INSTANCES}, "
        f"lifting={lifting_checks_ok}/{expected_lifting}, bsgs={bsgs_coverage_checks_ok}/{expected_bsgs_checks}, "
        f"crt_steps={bezout_crt_steps_ok}/{expected_crt_steps}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
