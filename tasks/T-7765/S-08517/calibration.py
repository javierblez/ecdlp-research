#!/usr/bin/env python3
"""T-7765: Pohlig-Hellman/Lim-Lee confinement split and cofactor-clearing
calibration on synthetic prime-field curves (pure stdlib, deterministic)."""
import json
import math


class RNG:
    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.s

    def randrange(self, a, b=None):
        if b is None:
            return self.next() % a
        return a + self.next() % (b - a)


def is_prime_mr(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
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


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return r


def ec_add(P, Q, p, a):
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


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add(R, base, p, a)
        k >>= 1
        if k:
            base = ec_add(base, base, p, a)
    return R


def small_dlog(S, T, q, p, a):
    cur = None
    for d in range(q):
        if cur == T:
            return d
        cur = ec_add(cur, S, p, a)
    return None


def bsgs(P, Q, p, a, order):
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, p, a)
    mP = ec_mul(m, P, p, a)
    negmP = ec_neg(mP, p)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            return (table[cur] + i * m) % order, m + i + 1
        cur = ec_add(cur, negmP, p, a)
    return None, m + m + 1


def solve_prime_power(q, e, base, target, p, a):
    pe = q ** e
    S = ec_mul(q ** (e - 1), base, p, a)
    prefix = 0
    for m in range(e):
        prefixP = ec_mul(prefix, base, p, a)
        diff = ec_add(target, ec_neg(prefixP, p), p, a)
        T = ec_mul(q ** (e - 1 - m), diff, p, a)
        d = small_dlog(S, T, q, p, a)
        if d is None:
            return None
        prefix += d * (q ** m)
    return prefix % pe


def crt_combine(residues, moduli):
    x = residues[0] % moduli[0]
    M = moduli[0]
    for r, m in zip(residues[1:], moduli[1:]):
        inv = pow(M, -1, m)
        t = ((r - x) * inv) % m
        x = x + M * t
        M *= m
    return x % M


def solve_ph(base, target, factors, order_total, p, a):
    residues = []
    moduli = []
    for q, e in factors:
        qe = q ** e
        cof = order_total // qe
        be = ec_mul(cof, base, p, a)
        te = ec_mul(cof, target, p, a)
        res = solve_prime_power(q, e, be, te, p, a)
        if res is None:
            return None
        residues.append(res)
        moduli.append(qe)
    return crt_combine(residues, moduli)


def main():
    violations = 0
    smooth_targets = 25
    smooth_solves = 0
    smooth_stage_steps = 0
    limlee_targets = 10
    limlee_extractions = 0
    limlee_fiber_checks = 0
    cofactor_clearing_checks = 0
    prime_curves_checked = 0
    prime_targets = 10
    prime_solves = 0
    prime_bsgs_steps_total = 0
    prime_stats = {}

    # (a) ~48-bit B-smooth composite-order supersingular curve y^2 = x^3 + 1
    pA = 258366861605669
    N_A = 258366861605670
    factors_A = [(2, 1), (3, 1), (5, 1), (41, 1), (53, 1), (67, 1),
                 (71, 1), (73, 1), (101, 1), (113, 1)]
    G_A = (6173726, 252740192696141)
    aA, bA = 0, 1
    pA_prime = is_prime_mr(pA)
    caseA_curve = (
        pA % 3 == 2
        and pA_prime
        and (G_A[1] * G_A[1] - (G_A[0] ** 3 + aA * G_A[0] + bA)) % pA == 0
        and ec_mul(N_A, G_A, pA, aA) is None
        and all(ec_mul(N_A // q, G_A, pA, aA) is not None for q, e in factors_A)
        and ((4 * aA ** 3 + 27 * bA ** 2) % pA != 0)
        and 2 * N_A > pA + 1 + 2 * math.isqrt(pA) + 2
    )
    if not caseA_curve:
        violations += 1
    prod_A = 1
    for q, e in factors_A:
        if not is_prime_mr(q):
            violations += 1
        prod_A *= q ** e
    if prod_A != N_A:
        violations += 1
    rngA = RNG(0x7765A001)
    for t in range(smooth_targets):
        k = 1 + rngA.randrange(N_A - 1)
        Q = ec_mul(k, G_A, pA, aA)
        krec = solve_ph(G_A, Q, factors_A, N_A, pA, aA)
        smooth_stage_steps += len(factors_A)
        if krec == k and ec_mul(krec, G_A, pA, aA) == Q:
            smooth_solves += 1
        else:
            violations += 1
    print(
        f"CASE_A p={pA} N={N_A} p_bits={pA.bit_length()} G={G_A} "
        f"certified={caseA_curve} smooth_solves={smooth_solves}/{smooth_targets}"
    )

    # (b) cofactor curve #E = h*r, h smooth, r 28-bit prime
    pB = 56371420769
    hB = 210
    rB = 268435337
    N_B = hB * rB
    G_B = (6173726, 56099601115)
    aB, bB = 0, 1
    h_factors = [(2, 1), (3, 1), (5, 1), (7, 1)]
    r_factors = [(rB, 1)]
    factors_B = h_factors + r_factors
    caseB_curve = (
        pB % 3 == 2
        and is_prime_mr(pB)
        and is_prime_mr(rB)
        and rB.bit_length() == 28
        and N_B == pB + 1
        and ((4 * aB ** 3 + 27 * bB ** 2) % pB != 0)
        and (G_B[1] * G_B[1] - (G_B[0] ** 3 + aB * G_B[0] + bB)) % pB == 0
        and ec_mul(N_B, G_B, pB, aB) is None
        and all(ec_mul(N_B // q, G_B, pB, aB) is not None for q, e in factors_B)
        and 2 * N_B > pB + 1 + 2 * math.isqrt(pB) + 2
    )
    if not caseB_curve:
        violations += 1
    G_h = ec_mul(rB, G_B, pB, aB)
    G_r = ec_mul(hB, G_B, pB, aB)
    if ec_mul(hB, G_h, pB, aB) is not None or ec_mul(rB, G_r, pB, aB) is not None:
        violations += 1
    rngB = RNG(0x7765B001)
    for t in range(limlee_targets):
        k = 1 + rngB.randrange(N_B - 1)
        Q = ec_mul(k, G_B, pB, aB)
        # Lim-Lee small-subgroup extraction: [r]Q lies in h-torsion
        T_h = ec_mul(rB, Q, pB, aB)
        if ec_mul(hB, T_h, pB, aB) is not None:
            violations += 1
        c_rec = solve_ph(G_h, T_h, h_factors, hB, pB, aB)
        if c_rec == k % hB:
            limlee_extractions += 1
        else:
            violations += 1
        # Information-theoretic fiber of k mod h over ZMod(h*r) has size r
        c_small = k % hB
        if len(range(c_small, N_B, hB)) == rB:
            limlee_fiber_checks += 1
        else:
            violations += 1
        # Cofactor clearing: [h]T_h = O (small torsion annihilated)
        if ec_mul(hB, T_h, pB, aB) is None:
            cofactor_clearing_checks += 1
        else:
            violations += 1
        # Cofactor-cleared public point lies in r-torsion and retains k mod r
        T_r = ec_mul(hB, Q, pB, aB)
        if (
            ec_mul(rB, T_r, pB, aB) is None
            and T_r is not None
            and T_r == ec_mul(k % rB, G_r, pB, aB)
        ):
            cofactor_clearing_checks += 1
        else:
            violations += 1
    print(
        f"CASE_B p={pB} N={N_B} h={hB} r={rB} r_bits={rB.bit_length()} "
        f"G={G_B} certified={caseB_curve} extractions={limlee_extractions}/{limlee_targets} "
        f"fiber_checks={limlee_fiber_checks} cofactor_checks={cofactor_clearing_checks}"
    )

    # (c) prime-order control curves (h=1): PH degenerates to Theta(sqrt(r)) BSGS
    prime_cases = [
        (1048423, 6, 1046701, (1, 997607), 20),
        (16777213, 7, 16770451, (6, 8949508), 24),
    ]
    for p, b, r, G, bits in prime_cases:
        a = 0
        if (
            not is_prime_mr(p)
            or not is_prime_mr(r)
            or p % 3 != 1
            or ((4 * a ** 3 + 27 * b * b) % p == 0)
            or (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p != 0
            or ec_mul(r, G, p, a) is not None
            or not (2 * r > p + 1 + 2 * math.isqrt(p) + 2)
        ):
            violations += 1
            continue
        prime_curves_checked += 1
        rng = RNG(0x7765C000 + bits)
        steps_sum = 0
        solved_here = 0
        for t in range(prime_targets):
            k = 1 + rng.randrange(r - 1)
            Q = ec_mul(k, G, p, a)
            krec, steps = bsgs(G, Q, p, a, r)
            steps_sum += steps
            if krec == k and ec_mul(krec, G, p, a) == Q:
                solved_here += 1
                prime_solves += 1
            else:
                violations += 1
        prime_bsgs_steps_total += steps_sum
        mean_steps = steps_sum / prime_targets
        prime_stats[f"prime_{bits}_mean_steps"] = round(mean_steps, 4)
        prime_stats[f"prime_{bits}_mean_steps_over_sqrt_r"] = round(
            mean_steps / math.sqrt(r), 6
        )
        prime_stats[f"prime_{bits}_solved"] = solved_here
        print(
            f"PRIME_CONTROL bits={bits} p={p} r={r} solved={solved_here}/{prime_targets} "
            f"mean_steps={mean_steps:.2f} mean_over_sqrt_r={mean_steps/math.sqrt(r):.4f}"
        )

    # Smooth BSGS work upper bound numeric check
    B_smooth = max(q for q, e in factors_A)
    L_smooth = len(factors_A)
    bsgs_work_sum = sum(math.isqrt(q) + 1 for q, e in factors_A)
    bound_ok = bsgs_work_sum <= L_smooth * (math.isqrt(B_smooth) + 1)
    if not bound_ok:
        violations += 1

    out = {
        "ok": violations == 0
        and caseA_curve
        and caseB_curve
        and smooth_solves == smooth_targets
        and limlee_extractions == limlee_targets
        and prime_curves_checked == len(prime_cases)
        and prime_solves == prime_targets * len(prime_cases),
        "violations": violations,
        "smooth_curve_p_bits": pA.bit_length(),
        "smooth_curve_N": N_A,
        "smooth_curve_smooth_B": B_smooth,
        "smooth_curve_factor_count": L_smooth,
        "smooth_curve_targets": smooth_targets,
        "smooth_curve_solves": smooth_solves,
        "smooth_stage_count_sum": smooth_stage_steps,
        "smooth_bsgs_work_sum": bsgs_work_sum,
        "smooth_bsgs_work_bound": L_smooth * (math.isqrt(B_smooth) + 1),
        "smooth_bsgs_work_bound_ok": bound_ok,
        "cofactor_curve_p": pB,
        "cofactor_curve_h": hB,
        "cofactor_curve_r_bits": rB.bit_length(),
        "cofactor_curve_N": N_B,
        "limlee_targets": limlee_targets,
        "limlee_extractions_ok": limlee_extractions,
        "limlee_fiber_size_checks": limlee_fiber_checks,
        "cofactor_clearing_checks": cofactor_clearing_checks,
        "prime_control_curves": prime_curves_checked,
        "prime_control_targets": prime_targets * prime_curves_checked,
        "prime_control_solves": prime_solves,
        "prime_control_bsgs_steps_total": prime_bsgs_steps_total,
        "finite_benchmarks_experimental": True,
        "no_o_sqrt_r_prime_order_claim": True,
        "named_curve_parameters_used": False,
    }
    out.update(prime_stats)
    print(
        "LABEL: synthetic finite calibration; prime-order controls are Theta(sqrt(r)) "
        "BSGS; no o(sqrt(r)) ECDLP claim."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
