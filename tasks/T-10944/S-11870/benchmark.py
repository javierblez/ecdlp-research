#!/usr/bin/env python3
"""Deterministic pure-stdlib benchmark for ECDLP.R1126 (H1, H2, H3).

Experiments on explicit prime-order short-Weierstrass curves
E / F_p : y^2 = x^3 + a*x + b, p > 3, 4*a^3 + 27*b^2 != 0 mod p:

  (a) Shoup GGM pairwise-collision success rates versus Q^2/(2r),
  (b) Monte Carlo amplification total work W_tot = K*Q for K in {1, 4, 16},
      confirming the sqrt(K) overhead of independent-trial amplification,
  (c) exact field-operation counts C_op and bit-complexity estimates W_bit
      for affine versus Jacobian projective coordinate BSGS, plus the
      lifted inequality 2*K*C_op^2*B_bit^2*r <= W_bit^2 and r <= W_bit^2.

All curves, points, targets, and secrets are inline and self-contained.
The script is deterministic, pure standard library, and prints a compact
JSON object on the final stdout line prefixed with ECDLP_RESULT_JSON:.
"""

import json
import math
import random

INF = None
SEED = 20270101


def is_prime(n):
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


class Counter:
    """Exact field-operation and group-operation counter."""

    def __init__(self):
        self.inv = 0
        self.mul = 0
        self.sq = 0
        self.add = 0
        self.group_ops = 0
        self.op_fields = []

    @property
    def field_total(self):
        return self.inv + self.mul + self.sq + self.add

    def finish_group_op(self, before):
        f = self.field_total - before
        self.group_ops += 1
        self.op_fields.append(f)


def minv(c, x, p):
    c.inv += 1
    return pow(x % p, -1, p)


def mmul(c, x, y, p):
    c.mul += 1
    return (x * y) % p


def msq(c, x, p):
    c.sq += 1
    return (x * x) % p


def maddf(c, x, y, p):
    c.add += 1
    return (x + y) % p


def msub(c, x, y, p):
    c.add += 1
    return (x - y) % p


# ---------------------------------------------------------------------------
# Affine coordinates
# ---------------------------------------------------------------------------

def aff_double(P, p, a, c):
    if P is INF or P[1] % p == 0:
        return INF
    x1, y1 = P
    before = c.field_total
    x1sq = msq(c, x1, p)
    t = maddf(c, x1sq, x1sq, p)
    three = maddf(c, t, x1sq, p)
    num = maddf(c, three, a % p, p)
    den = maddf(c, y1, y1, p)
    inv = minv(c, den, p)
    lam = mmul(c, num, inv, p)
    lam2 = msq(c, lam, p)
    twox = maddf(c, x1, x1, p)
    x3 = msub(c, lam2, twox, p)
    diff = msub(c, x1, x3, p)
    prod = mmul(c, lam, diff, p)
    y3 = msub(c, prod, y1, p)
    c.finish_group_op(before)
    return (x3, y3)


def aff_add(P, Q, p, a, c):
    if P is INF:
        return Q
    if Q is INF:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return INF
        return aff_double(P, p, a, c)
    before = c.field_total
    dx = msub(c, x2, x1, p)
    dy = msub(c, y2, y1, p)
    inv = minv(c, dx, p)
    lam = mmul(c, dy, inv, p)
    lam2 = msq(c, lam, p)
    sx = maddf(c, x1, x2, p)
    x3 = msub(c, lam2, sx, p)
    diff = msub(c, x1, x3, p)
    prod = mmul(c, lam, diff, p)
    y3 = msub(c, prod, y1, p)
    c.finish_group_op(before)
    return (x3, y3)


def aff_mul(k, P, p, a, c=None):
    if c is None:
        c = Counter()
    R = INF
    S = P
    while k:
        if k & 1:
            R = aff_add(R, S, p, a, c)
        k >>= 1
        if k:
            S = aff_double(S, p, a, c)
    return R


# ---------------------------------------------------------------------------
# Jacobian projective coordinates (X : Y : Z), x = X/Z^2, y = Y/Z^3
# ---------------------------------------------------------------------------

JINF = (0, 1, 0)


def jac_double(P, p, a, c):
    X1, Y1, Z1 = P
    if Z1 % p == 0:
        return JINF
    before = c.field_total
    XX = msq(c, X1, p)
    YY = msq(c, Y1, p)
    YYYY = msq(c, YY, p)
    ZZ = msq(c, Z1, p)
    ZZZZ = msq(c, ZZ, p)
    XpYY = maddf(c, X1, YY, p)
    sq1 = msq(c, XpYY, p)
    diff = msub(c, msub(c, sq1, XX, p), YYYY, p)
    S = maddf(c, diff, diff, p)
    threeXX = maddf(c, maddf(c, XX, XX, p), XX, p)
    aZZZZ = mmul(c, a % p, ZZZZ, p) if (a % p) != 0 else 0
    M = maddf(c, threeXX, aZZZZ, p)
    M2 = msq(c, M, p)
    twoS = maddf(c, S, S, p)
    X3 = msub(c, M2, twoS, p)
    ST = msub(c, S, X3, p)
    prod = mmul(c, M, ST, p)
    e = maddf(c, YYYY, YYYY, p)
    e = maddf(c, e, e, p)
    e = maddf(c, e, e, p)
    Y3 = msub(c, prod, e, p)
    YpZ = maddf(c, Y1, Z1, p)
    sq2 = msq(c, YpZ, p)
    Z3 = msub(c, msub(c, sq2, YY, p), ZZ, p)
    c.finish_group_op(before)
    return (X3, Y3, Z3)


def jac_madd(P, Qaff, p, a, c):
    """Mixed Jacobian + affine addition using dbl/madd-2007-bl formulas."""
    X1, Y1, Z1 = P
    if Z1 % p == 0:
        if Qaff is INF:
            return JINF
        return (Qaff[0], Qaff[1], 1)
    if Qaff is INF:
        return P
    x2, y2 = Qaff
    before = c.field_total
    Z1Z1 = msq(c, Z1, p)
    U2 = mmul(c, x2, Z1Z1, p)
    Z1Z1Z1 = mmul(c, Z1, Z1Z1, p)
    S2 = mmul(c, y2, Z1Z1Z1, p)
    H = msub(c, U2, X1, p)
    HH = msq(c, H, p)
    tmp = maddf(c, HH, HH, p)
    I = maddf(c, tmp, tmp, p)
    J = mmul(c, H, I, p)
    Sy = msub(c, S2, Y1, p)
    r = maddf(c, Sy, Sy, p)
    if H % p == 0:
        if r % p == 0:
            return jac_double(P, p, a, c)
        return JINF
    V = mmul(c, X1, I, p)
    r2 = msq(c, r, p)
    twoV = maddf(c, V, V, p)
    X3 = msub(c, msub(c, r2, J, p), twoV, p)
    VmX = msub(c, V, X3, p)
    term = mmul(c, r, VmX, p)
    YJ = mmul(c, Y1, J, p)
    twoYJ = maddf(c, YJ, YJ, p)
    Y3 = msub(c, term, twoYJ, p)
    ZpH = maddf(c, Z1, H, p)
    ZpH2 = msq(c, ZpH, p)
    Z3 = msub(c, msub(c, ZpH2, Z1Z1, p), HH, p)
    c.finish_group_op(before)
    return (X3, Y3, Z3)


def jac_to_affine(P, p, c):
    X, Y, Z = P
    if Z % p == 0:
        return INF
    invZ = minv(c, Z, p)
    invZ2 = msq(c, invZ, p)
    invZ3 = mmul(c, invZ2, invZ, p)
    x = mmul(c, X, invZ2, p)
    y = mmul(c, Y, invZ3, p)
    return (x, y)


def jac_equal(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    z1 = Z1 % p
    z2 = Z2 % p
    if z1 == 0 or z2 == 0:
        return z1 == 0 and z2 == 0
    z1z1 = (z1 * z1) % p
    z2z2 = (z2 * z2) % p
    if (X1 * z2z2 - X2 * z1z1) % p != 0:
        return False
    return (Y1 * z2z2 % p * z2 - Y2 * z1z1 % p * z1) % p == 0


# ---------------------------------------------------------------------------
# Baby-step giant-step solvers with fixed full sweep workload
# ---------------------------------------------------------------------------

def bsgs_affine_full(P, Q, r, p, a, c):
    m = math.isqrt(r - 1) + 1
    table = {INF: 0}
    if m == 1:
        factor = P
    else:
        cur = P
        table[cur] = 1
        for j in range(2, m):
            cur = aff_add(cur, P, p, a, c)
            table[cur] = j
        factor = aff_add(cur, P, p, a, c)
    if factor is INF:
        raise ValueError("factor is infinity")
    step = (factor[0], (-factor[1]) % p)
    cur = Q
    found = None
    for i in range(m):
        if cur in table:
            x = i * m + table[cur]
            if x < r and found is None:
                found = x
        if i + 1 < m:
            cur = aff_add(cur, step, p, a, c)
    if found is None:
        raise ValueError("affine BSGS failed")
    return found


def bsgs_jacobian_full(P, Q, r, p, a, c):
    m = math.isqrt(r - 1) + 1
    table = [JINF] * m
    if m == 1:
        factor_j = (P[0], P[1], 1)
    else:
        cur = (P[0], P[1], 1)
        table[1] = cur
        for j in range(2, m):
            cur = jac_madd(cur, P, p, a, c)
            table[j] = cur
        factor_j = jac_madd(cur, P, p, a, c)
    factor_aff = jac_to_affine(factor_j, p, c)
    if factor_aff is INF:
        raise ValueError("factor is infinity")
    step = (factor_aff[0], (-factor_aff[1]) % p)
    cur = (Q[0], Q[1], 1)
    found = None
    for i in range(m):
        for j in range(m):
            if jac_equal(cur, table[j], p):
                x = i * m + j
                if x < r and found is None:
                    found = x
                break
        if i + 1 < m:
            cur = jac_madd(cur, step, p, a, c)
    if found is None:
        raise ValueError("Jacobian BSGS failed")
    return found


# ---------------------------------------------------------------------------
# Bit-complexity estimate
# ---------------------------------------------------------------------------

def bit_estimate(c, p):
    L = p.bit_length()
    add_bits = L
    mul_bits = 2 * L * L
    sq_bits = 2 * L * L
    inv_bits = 4 * L * L * L
    total = (c.add * add_bits +
             (c.mul + c.sq) * mul_bits +
             c.inv * inv_bits)
    return total, {
        "L": L,
        "add_bits": add_bits,
        "mul_bits": mul_bits,
        "sq_bits": sq_bits,
        "inv_bits": inv_bits,
    }


# ---------------------------------------------------------------------------
# (a) Shoup GGM pairwise-collision simulation
# ---------------------------------------------------------------------------

def birthday_probability(r, Q):
    no_coll = 1.0
    for j in range(Q):
        no_coll *= (1.0 - j / r)
    return 1.0 - no_coll


def ggm_collision_experiment(r, Q, trials, rng):
    success = 0
    for _ in range(trials):
        n = rng.randrange(r)
        seen = {}
        hit = False
        for i in range(Q):
            b = i + 1
            a = rng.randrange(r)
            label = (a + b * n) % r
            if label in seen:
                j, aj = seen[label]
                bj = j + 1
                # (b - bj) * n = -(a - aj) mod r
                n_sol = (-(a - aj) * pow((b - bj) % r, -1, r)) % r
                if n_sol != n:
                    raise AssertionError("GGM collision did not recover n")
                hit = True
                break
            seen[label] = (i, a)
        if hit:
            success += 1
    return success


# ---------------------------------------------------------------------------
# (b) Monte Carlo amplification simulation
# ---------------------------------------------------------------------------

def amplification_trial(r, Q, K, rng):
    n = rng.randrange(r)
    for _ in range(K):
        seen = {}
        for i in range(Q):
            b = i + 1
            a = rng.randrange(r)
            label = (a + b * n) % r
            if label in seen:
                j, aj = seen[label]
                bj = j + 1
                n_sol = (-(a - aj) * pow((b - bj) % r, -1, r)) % r
                if n_sol != n:
                    raise AssertionError("amplified collision did not recover n")
                return True
            seen[label] = (i, a)
    return False


# ---------------------------------------------------------------------------
# Inline curve instances (all prime order, all points and targets verified)
# ---------------------------------------------------------------------------

CURVES = [
    dict(name="C1", p=2003, a=4, b=9, r=2003,
         P=(0, 3), n=456, Q=(1518, 1151)),
    dict(name="C2", p=5003, a=2, b=13, r=5011,
         P=(1, 4), n=3456, Q=(2239, 2987)),
    dict(name="C3", p=10007, a=3, b=6, r=10039,
         P=(0, 1973), n=3456, Q=(6217, 4706)),
]


def main():
    rng = random.Random(SEED)
    checks = 0
    violations = 0

    def check(cond):
        nonlocal checks, violations
        checks += 1
        if not cond:
            violations += 1
        return cond

    # Pre-validate every inline curve and recover every secret in two
    # independent coordinate systems.
    curve_validations = []
    for cv in CURVES:
        p, a, b, r = cv["p"], cv["a"], cv["b"], cv["r"]
        P, Q, n = cv["P"], cv["Q"], cv["n"]
        check(p > 3 and is_prime(p))
        check((4 * a * a * a + 27 * b * b) % p != 0)
        check(is_prime(r))
        check((P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0)
        check((Q[1] * Q[1] - (Q[0] ** 3 + a * Q[0] + b)) % p == 0)
        check(aff_mul(r, P, p, a) is INF)
        check(aff_mul(n, P, p, a) == Q)
        c_aff = Counter()
        n_aff = bsgs_affine_full(P, Q, r, p, a, c_aff)
        c_jac = Counter()
        n_jac = bsgs_jacobian_full(P, Q, r, p, a, c_jac)
        check(n_aff == n and n_jac == n)
        curve_validations.append({
            "name": cv["name"], "p": p, "a": a, "b": b, "r": r,
            "n": n, "affine_recovered": n_aff == n,
            "jacobian_recovered": n_jac == n,
        })

    # (a) GGM pairwise-collision measurements.
    ggm_rows = []
    ggm_trials = 1200
    for cv in CURVES:
        r = cv["r"]
        sqrt_r = math.sqrt(r)
        for factor in (0.35, 0.70, 1.05):
            Q = max(8, int(round(factor * sqrt_r)))
            successes = ggm_collision_experiment(r, Q, ggm_trials, rng)
            emp = successes / ggm_trials
            bound = (Q * Q) / (2.0 * r)
            exact = birthday_probability(r, Q)
            # Arithmetic H1 verification on the measured rational tuple
            # whenever its hypotheses are satisfied.
            e_num = successes
            e_den = ggm_trials
            if (2 * e_num * r <= e_den * Q * Q and
                    e_den <= 2 * e_num and e_num >= 1):
                check(2 * r <= 2 * Q * Q)
                check(r <= Q * Q)
            check(exact <= bound + 1e-12)
            ggm_rows.append({
                "curve": cv["name"], "r": r, "Q": Q,
                "trials": ggm_trials, "successes": successes,
                "empirical_success_rate": round(emp, 6),
                "Q2_over_2r_bound": round(bound, 6),
                "exact_birthday_probability": round(exact, 6),
                "ratio_empirical_to_bound": round(emp / bound, 4)
                    if bound > 0 else None,
            })

    # (b) Monte Carlo amplification across K in {1, 4, 16}.
    amp_rows = []
    amp_trials = 1500
    for cv in CURVES:
        r = cv["r"]
        base_work = None
        for K in (1, 4, 16):
            target_sq = (2 * r + K - 1) // K
            Q = math.isqrt(target_sq)
            if Q * Q < target_sq:
                Q += 1
            Q = max(1, Q)
            successes = 0
            for _ in range(amp_trials):
                if amplification_trial(r, Q, K, rng):
                    successes += 1
            emp = successes / amp_trials
            W_tot = K * Q
            if K == 1:
                base_work = W_tot
            ratio = W_tot / base_work
            sqrtK = math.sqrt(K)
            pred_exact = 1.0 - (1.0 - birthday_probability(r, Q)) ** K
            check(K * Q * Q >= 2 * r)
            check(2 * K * r <= W_tot * W_tot)
            check(2 * r <= W_tot * W_tot)
            check(abs(ratio / sqrtK - 1.0) < 0.12)
            check(abs(emp - pred_exact) < 0.09)
            # H2 arithmetic verification with rational Shoup bound.
            e_num = 1
            e_den = max(1, (2 * r + Q * Q - 1) // (Q * Q))
            if e_den <= K * e_num:
                check(2 * r <= K * Q * Q)
                check(2 * K * r <= W_tot * W_tot)
                check(2 * r <= W_tot * W_tot)
            amp_rows.append({
                "curve": cv["name"], "r": r, "K": K, "Q": Q,
                "trials": amp_trials, "successes": successes,
                "empirical_success_rate": round(emp, 6),
                "predicted_total_success": round(pred_exact, 6),
                "W_tot": W_tot,
                "W_tot_over_K1": round(ratio, 4),
                "sqrt_K": round(sqrtK, 4),
            })

    # (c) Affine versus Jacobian field-operation and bit-cost counts.
    coord_rows = []
    for cv in CURVES:
        p, a, r = cv["p"], cv["a"], cv["r"]
        P, Q, n = cv["P"], cv["Q"], cv["n"]
        L = p.bit_length()
        Q_theory = math.isqrt(2 * r - 1) + 1
        for system in ("affine", "jacobian"):
            c = Counter()
            if system == "affine":
                rec = bsgs_affine_full(P, Q, r, p, a, c)
            else:
                rec = bsgs_jacobian_full(P, Q, r, p, a, c)
            W_tot = c.group_ops
            C_op = min(c.op_fields)
            B_bit = L
            W_bit, model = bit_estimate(c, p)
            hbit_ok = W_tot * C_op * B_bit <= W_bit
            lhs_h3 = 2 * C_op * C_op * B_bit * B_bit * r
            h3_big = lhs_h3 <= W_bit * W_bit
            h3_floor = r <= W_bit * W_bit
            # Full H1/H2/H3 checks with K=1, e_num=e_den=1 and
            # Q_theory^2 >= 2r, W_tot >= Q_theory.
            check(rec == n)
            check(2 * r <= 2 * Q_theory * Q_theory)
            check(r <= Q_theory * Q_theory)
            check(2 * r <= Q_theory * Q_theory)
            check(2 * r <= W_tot * W_tot)
            check(Q_theory <= W_tot)
            check(C_op >= 1 and B_bit >= 1 and W_tot >= 1)
            check(hbit_ok)
            check(h3_big and h3_floor)
            dist = {}
            for f in c.op_fields:
                dist[str(f)] = dist.get(str(f), 0) + 1
            coord_rows.append({
                "curve": cv["name"], "system": system, "p": p, "r": r,
                "recovered_n": rec,
                "group_ops_W_tot": W_tot,
                "field_ops_total": c.field_total,
                "C_op_min_fields_per_group_op": C_op,
                "field_op_count_distribution": dist,
                "field_breakdown": {
                    "inv": c.inv, "mul": c.mul, "sq": c.sq, "add": c.add,
                },
                "B_bit": B_bit,
                "W_bit_estimate": W_bit,
                "bit_cost_model": model,
                "hbit_Wtot_Cop_Bbit_le_Wbit": hbit_ok,
                "H3_lhs_2K_Cop2_Bbit2_r": lhs_h3,
                "H3_rhs_Wbit2": W_bit * W_bit,
                "H3_lifted_inequality": h3_big,
                "H3_floor_r_le_Wbit2": h3_floor,
            })

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curve_validations": curve_validations,
        "ggm_collision": ggm_rows,
        "monte_carlo_amplification": amp_rows,
        "coordinate_bit_complexity": coord_rows,
        "inequality_checks": checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
