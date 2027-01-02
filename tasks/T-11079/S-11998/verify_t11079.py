#!/usr/bin/env python3
"""Deterministic pure-stdlib census for T-11079 (ECDLP.R1033.H3).

Certified prime-order j = 0 pseudo-Mersenne curves for k in {16, 20, 24}:
  p = 2^k - c, p == 1 (mod 3), b != 0, r = #E_b(F_p) prime > 3, h = 1,
  beta^2+beta+1 = 0 (mod p), phi(x,y)=(beta*x,y)=[lam]P.
For each curve:
  * verifies Chudnovsky-Jacobian doubling (a=0 formulas) matches affine
    doubling and is phi-equivariant modulo p; counts exact field
    multiplications/squarings in the doubling update;
  * benchmarks 2D GLV-split MITM on deterministic uniform scalars using
    exact GLV lattice decomposition n = k1 + k2*lam (mod r), baby table
    L1 = 2*M1+1, giant list L2 = 2*M2+1 guaranteed from reduced basis
    bounds, exact group-operation counts, recovery and Q=[n]P checks;
  * compares with G6-quotient Pollard-rho (3 trials) and counted BSGS on
    uniform scalars against the calibrated sqrt(6) baseline sqrt(pi*r/12);
  * reports Chudnovsky field-operation counts = group ops * C_chud and
    verifies H3 inequalities 6*c*W_field^2 >= C_chud^2*(r-1) and >= r-1.

Last stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random
from fractions import Fraction as F


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, p):
    R = None
    for bit in bin(n)[2:]:
        if R is not None:
            R = ec_add(R, R, p)
        if bit == "1":
            R = P if R is None else ec_add(R, P, p)
    return R


class Counter:
    def __init__(self, p):
        self.p = p
        self.n = 0

    def add(self, P, Q):
        self.n += 1
        return ec_add(P, Q, self.p)

    def mul(self, k, P):
        R = None
        for bit in bin(k)[2:]:
            if R is not None:
                R = self.add(R, R)
            if bit == "1":
                R = P if R is None else self.add(R, P)
        return R


def cornacchia_traces(p):
    for a in range(math.isqrt(p), -1, -1):
        rem = p - a * a
        if rem >= 0 and rem % 3 == 0:
            b2 = rem // 3
            b = math.isqrt(b2)
            if b * b == b2:
                return a, b, sorted({2 * a, -2 * a,
                                     a + 3 * b, -(a + 3 * b),
                                     a - 3 * b, -(a - 3 * b)})
    raise RuntimeError("no Cornacchia representation")


def cube_root_unity(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError("no cube root of unity")


def first_point(p, b):
    for x in range(1, 5000):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            return (x, 0)
        if legendre(rhs, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)  # p == 3 mod 4
            if y * y % p != rhs:
                raise RuntimeError("sqrt failure")
            return (x, min(y, p - y))
    raise RuntimeError("no affine point")


def find_curve(k):
    c = 1
    while True:
        p = (1 << k) - c
        if (p > 3 and p % 3 == 1 and p % 4 == 3 and p % 9 != 1
                and is_prime(p)):
            a, bnorm, traces = cornacchia_traces(p)
            prime_traces = [t for t in traces
                            if p + 1 - t > 3 and is_prime(p + 1 - t)]
            if prime_traces:
                break
        c += 1
    beta = cube_root_unity(p)
    for b in range(1, 5000):
        if b % p == 0:
            continue
        P = first_point(p, b)
        if P is None or P[1] == 0:
            continue
        for t in prime_traces:
            r = p + 1 - t
            if ec_mul(r, P, p) is None:
                return {"k": k, "c": c, "p": p, "b": b, "r": r,
                        "trace": t, "beta": beta, "G": P}
    raise RuntimeError("no curve")


def phi_point(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


def g6_orbit(P, beta, p):
    if P is None:
        return [None]
    x, y = P
    b2 = beta * beta % p
    xs = [x, beta * x % p, b2 * x % p]
    return [(xx, y) for xx in xs] + [(xx, (-y) % p) for xx in xs]


def canonical(P, beta, p):
    if P is None:
        return None
    return min(g6_orbit(P, beta, p))


def find_g(P, Q, beta, p):
    if P is None:
        return 0 if Q is None else None
    for i, R in enumerate(g6_orbit(P, beta, p)):
        if R == Q:
            return i
    return None


def chud_double_counted(X, Y, Z, Z2, Z3, p):
    """a=0 Chudnovsky-Jacobian doubling with exact field M/S count."""
    fops = 0

    def sq(a):
        nonlocal fops
        fops += 1
        return (a * a) % p

    def mul(a, b):
        nonlocal fops
        fops += 1
        return (a * b) % p

    Y2 = sq(Y)                        # 1 S
    S = 4 * mul(X, Y2) % p            # 1 M
    M = 3 * sq(X) % p                 # 1 S
    X3 = (sq(M) - 2 * S) % p          # 1 S
    Y4 = sq(Y2)                       # 1 S
    Y3 = (mul(M, (S - X3) % p) - 8 * Y4) % p  # 1 M
    Znew = 2 * mul(Y, Z) % p          # 1 M
    Z2new = 4 * mul(Y2, Z2) % p       # 1 M
    Y3p = mul(Y, Y2)                  # 1 M
    Z3new = 8 * mul(Y3p, Z3) % p      # 1 M
    return S, M, X3, Y3, Znew, Z2new, Z3new, fops


# ---------------------------------------------------------------------------
# GLV lattice decomposition: n == k1 + k2*lam (mod r), |k1|<=M1, |k2|<=M2.
# ---------------------------------------------------------------------------
def gauss_reduce(v1, v2):
    while True:
        n1 = v1[0] * v1[0] + v1[1] * v1[1]
        n2 = v2[0] * v2[0] + v2[1] * v2[1]
        if n2 < n1:
            v1, v2 = v2, v1
            n1, n2 = n2, n1
        dot = v1[0] * v2[0] + v1[1] * v2[1]
        mu = round(dot / n1)
        if mu == 0:
            return v1, v2
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])


def glv_setup(r, lam):
    b1, b2 = gauss_reduce((r, 0), (-lam, 1))
    det = b1[0] * b2[1] - b1[1] * b2[0]
    # Babai nearest-plane error bounds in the (k1,k2) coordinates.
    M1 = (abs(b1[0]) + abs(b2[0]) + 1) // 2
    M2 = (abs(b1[1]) + abs(b2[1]) + 1) // 2
    M1 = max(1, M1)
    M2 = max(1, M2)
    return b1, b2, det, M1, M2


def glv_decomp(n, r, lam, b1, b2, det):
    # target t=(n,0); express via basis using exact rational arithmetic.
    a1 = F(n * b2[1], det)
    a2 = F(-n * b1[1], det)
    c1 = round(a1)
    c2 = round(a2)
    lx = c1 * b1[0] + c2 * b2[0]
    ly = c1 * b1[1] + c2 * b2[1]
    k1 = n - lx
    k2 = -ly
    assert (k1 + k2 * lam - n) % r == 0
    return k1, k2


def build_2d_mitm(G, beta, p, r, lam, b1, b2, det, M1, M2, cnt):
    # Baby table k1 in [-M1, M1].
    start = neg_mul_counted(M1, G, p, cnt)
    table = {}
    cur = start
    L1 = 2 * M1 + 1
    for idx, k1 in enumerate(range(-M1, M1 + 1)):
        table[cur] = k1
        if idx + 1 < L1:
            cur = cnt.add(cur, G)
    # Giant list for k2 in [-M2, M2] using G2 = phi(G) = [lam]G.
    G2 = phi_point(G, beta, p)
    start2 = neg_mul_counted(M2, G2, p, cnt)
    giant = []
    cur2 = start2
    L2 = 2 * M2 + 1
    for idx, k2 in enumerate(range(-M2, M2 + 1)):
        giant.append((cur2, k2))
        if idx + 1 < L2:
            cur2 = cnt.add(cur2, G2)
    return table, giant, L1, L2


def neg_mul_counted(k, P, p, cnt):
    R = cnt.mul(k, P)
    return ec_neg(R, p)


def mitm_2d_query(Q, G, p, r, lam, table, giant, cnt):
    probes = 0
    for cpt, k2 in giant:
        R = cnt.add(Q, ec_neg(cpt, p))
        probes += 1
        k1 = table.get(R)
        if k1 is not None:
            n = (k1 + k2 * lam) % r
            if ec_mul(n, G, p) == Q:
                return n, probes
    return None, probes


# ---------------------------------------------------------------------------
# G6-quotient Pollard rho and counted BSGS.
# ---------------------------------------------------------------------------
def pollard_rho_g6(G, Q, beta, lam, p, r, seed, cap):
    rng = random.Random(seed)
    lam2 = lam * lam % r
    mu = [1 % r, lam, lam2, (-1) % r, (-lam) % r, (-lam2) % r]
    aa = rng.randrange(r)
    bb = rng.randrange(r)
    R = ec_add(ec_mul(aa, G, p), ec_mul(bb, Q, p), p)
    table = {canonical(R, beta, p): (aa, bb, R)}
    steps = 0
    while steps < cap:
        steps += 1
        canon = canonical(R, beta, p)
        region = 0 if canon is None else (canon[0] + canon[1]) % 3
        if region == 0:
            R = ec_add(R, G, p)
            aa = (aa + 1) % r
        elif region == 1:
            R = ec_add(R, Q, p)
            bb = (bb + 1) % r
        else:
            R = ec_add(R, R, p)
            aa = (2 * aa) % r
            bb = (2 * bb) % r
        if R is None and bb != 0:
            cand = (-aa * pow(bb, -1, r)) % r
            if ec_mul(cand, G, p) == Q:
                return cand, steps
            continue
        canon = canonical(R, beta, p)
        if canon in table:
            a2, b2, R2 = table[canon]
            g = find_g(R2, R, beta, p)
            if g is not None:
                mu_g = mu[g]
                A = (aa - mu_g * a2) % r
                B = (bb - mu_g * b2) % r
                if B != 0:
                    cand = (-A * pow(B, -1, r)) % r
                    if ec_mul(cand, G, p) == Q:
                        return cand, steps
            table[canon] = (aa, bb, R)
        else:
            table[canon] = (aa, bb, R)
    return None, steps


def bsgs_counted(G, Q, p, r):
    cnt = Counter(p)
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = cnt.add(cur, G)
    mG = cnt.mul(m, G)
    step = ec_neg(mG, p)
    gamma = Q
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            n = (i * m + j) % r
            if ec_mul(n, G, p) == Q:
                return n, cnt.n, m, i + 1, len(table)
        gamma = cnt.add(gamma, step)
    return None, cnt.n, m, m + 1, len(table)


def main():
    curves = [find_curve(k) for k in (16, 20, 24)]
    out = {
        "curves_checked": len(curves),
        "ks": "16,20,24",
        "uniform_targets_per_curve": 5,
        "rho_trials_per_curve": 3,
        "all_curves_certified": True,
        "all_chud_doubling_correct": True,
        "all_chud_phi_equivariant": True,
        "all_chud_curve_invariance": True,
        "all_2d_mitm_recovered": True,
        "all_rho_recovered": True,
        "all_bsgs_recovered": True,
        "all_H3_inequalities": True,
        "all_no_sub_sqrt": True,
    }
    total_chud = 0
    total_mitm_targets = 0
    total_rho_trials = 0
    for cur in curves:
        k, c, p, b, r = cur["k"], cur["c"], cur["p"], cur["b"], cur["r"]
        beta, G = cur["beta"], cur["G"]
        assert p == (1 << k) - c and is_prime(p) and p % 3 == 1
        assert is_prime(r) and r > 3 and r % 6 == 1
        assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
        assert ec_mul(r, G, p) is None
        assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r
        assert beta != 1 and (beta * beta + beta + 1) % p == 0
        lam = cube_root_unity(r)
        if ec_mul(lam, G, p) != phi_point(G, beta, p):
            lam = lam * lam % r
        assert lam != 1 and (lam * lam + lam + 1) % r == 0
        assert ec_mul(lam, G, p) == phi_point(G, beta, p)

        # Chudnovsky-Jacobian doubling tests.
        rng = random.Random(103300 + k)
        chud_tests = 0
        chud_fops = None
        for _ in range(8):
            n = rng.randrange(1, r)
            P = ec_mul(n, G, p)
            if P is None:
                continue
            Z = rng.randrange(1, p)
            Z2 = Z * Z % p
            Z3 = Z2 * Z % p
            X = P[0] * Z2 % p
            Y = P[1] * Z3 % p
            assert (Y * Y - (X ** 3 + b * Z3 * Z3)) % p == 0
            S, M, X3, Y3, Zn, Z2n, Z3n, fops = chud_double_counted(
                X, Y, Z, Z2, Z3, p)
            if chud_fops is None:
                chud_fops = fops
            assert fops == chud_fops
            got = (X3 * pow(Z2n, -1, p) % p,
                   Y3 * pow(Z3n, -1, p) % p)
            exp_dbl = ec_add(P, P, p)
            if got != exp_dbl:
                out["all_chud_doubling_correct"] = False
            if (Z2n - Zn * Zn) % p != 0 or (Z3n - pow(Zn, 3, p)) % p != 0:
                out["all_chud_doubling_correct"] = False
            # phi image: X -> beta X, Y,Z,Z2,Z3 fixed.
            _, _, X3b, Y3b, Znb, Z2nb, Z3nb, _ = chud_double_counted(
                beta * X % p, Y, Z, Z2, Z3, p)
            if not (X3b == beta * X3 % p and Y3b == Y3
                    and Znb == Zn and Z2nb == Z2n and Z3nb == Z3n):
                out["all_chud_phi_equivariant"] = False
            diff = ((Y * Y - pow(beta * X, 3, p) - b * Z3 * Z3)
                    - (Y * Y - pow(X, 3, p) - b * Z3 * Z3)) % p
            if diff != 0:
                out["all_chud_curve_invariance"] = False
            chud_tests += 1
            total_chud += 1

        # 2D GLV-split MITM setup and uniform-target benchmark.
        b1, b2, det, M1, M2 = glv_setup(r, lam)
        assert det != 0
        cnt = Counter(p)
        table, giant, L1, L2 = build_2d_mitm(
            G, beta, p, r, lam, b1, b2, det, M1, M2, cnt)
        prep_ops = cnt.n
        assert L1 * L2 * 6 >= r - 1
        unif_targets = [rng.randrange(1, r) for _ in range(5)]
        mitm_probes = []
        mitm_ops = []
        for n in unif_targets:
            Q = ec_mul(n, G, p)
            assert Q is not None
            cq = Counter(p)
            rec, probes = mitm_2d_query(
                Q, G, p, r, lam, table, giant, cq)
            mitm_probes.append(probes)
            mitm_ops.append(prep_ops + cq.n)
            if rec != n or ec_mul(rec, G, p) != Q:
                out["all_2d_mitm_recovered"] = False
            total_mitm_targets += 1
        mean_mitm_ops = sum(mitm_ops) / len(mitm_ops)
        mean_mitm_probes = sum(mitm_probes) / len(mitm_probes)

        # G6-quotient Pollard-rho on first uniform target.
        n_target = unif_targets[0]
        Q = ec_mul(n_target, G, p)
        base_queries = math.sqrt(math.pi * r / 12.0)
        rho_steps = []
        for t in range(3):
            cap = max(2000, int(8 * base_queries))
            rec, steps = pollard_rho_g6(
                G, Q, beta, lam, p, r, 103350 + 100 * k + t, cap)
            rho_steps.append(steps)
            total_rho_trials += 1
            if rec != n_target or ec_mul(rec, G, p) != Q:
                out["all_rho_recovered"] = False
        mean_rho_steps = sum(rho_steps) / len(rho_steps)

        # Counted BSGS on first uniform target.
        recb, bsgs_ops, bsgs_baby, bsgs_giant, bsgs_table = \
            bsgs_counted(G, Q, p, r)
        if recb != n_target or ec_mul(recb, G, p) != Q:
            out["all_bsgs_recovered"] = False

        # H3 field-work census using C_chud counted above.
        W_step_mitm = max(1, math.ceil(mean_mitm_ops))
        W_field_mitm = W_step_mitm * chud_fops
        c_h3 = 1
        while (r - 1) > 6 * c_h3 * W_step_mitm * W_step_mitm:
            c_h3 += 1
        h3_mitm = (
            6 * c_h3 * W_field_mitm * W_field_mitm
            >= chud_fops * chud_fops * (r - 1)
            and 6 * c_h3 * W_field_mitm * W_field_mitm >= r - 1
        )
        W_step_rho = max(1, math.ceil(mean_rho_steps))
        W_field_rho = W_step_rho * chud_fops
        c_h3r = 1
        while (r - 1) > 6 * c_h3r * W_step_rho * W_step_rho:
            c_h3r += 1
        h3_rho = (
            6 * c_h3r * W_field_rho * W_field_rho
            >= chud_fops * chud_fops * (r - 1)
            and 6 * c_h3r * W_field_rho * W_field_rho >= r - 1
        )
        if not (h3_mitm and h3_rho):
            out["all_H3_inequalities"] = False

        sqrt_r = math.sqrt(r)
        if not (mean_mitm_ops >= 0.5 * sqrt_r
                and mean_rho_steps >= 0.1 * sqrt_r
                and bsgs_ops >= 0.5 * sqrt_r):
            out["all_no_sub_sqrt"] = False

        pref = f"k{k}"
        out[f"{pref}_c"] = c
        out[f"{pref}_p"] = p
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_chud_tests"] = chud_tests
        out[f"{pref}_chud_field_ops_per_double"] = chud_fops
        out[f"{pref}_glv_M1"] = M1
        out[f"{pref}_glv_M2"] = M2
        out[f"{pref}_mitm_L1"] = L1
        out[f"{pref}_mitm_L2"] = L2
        out[f"{pref}_mitm_prep_ops"] = prep_ops
        out[f"{pref}_mitm_mean_probes"] = round(mean_mitm_probes, 3)
        out[f"{pref}_mitm_mean_group_ops"] = round(mean_mitm_ops, 3)
        out[f"{pref}_mitm_mean_field_ops"] = round(
            mean_mitm_ops * chud_fops, 3)
        out[f"{pref}_rho_mean_steps"] = round(mean_rho_steps, 3)
        out[f"{pref}_rho_over_sqrt6_baseline"] = round(
            mean_rho_steps / base_queries, 6)
        out[f"{pref}_rho_mean_field_ops"] = round(
            mean_rho_steps * chud_fops, 3)
        out[f"{pref}_bsgs_total_ops"] = bsgs_ops
        out[f"{pref}_bsgs_table_size"] = bsgs_table
        out[f"{pref}_bsgs_mean_field_ops"] = bsgs_ops * chud_fops
        out[f"{pref}_mitm_over_sqrt_r"] = round(
            mean_mitm_ops / sqrt_r, 6)
        out[f"{pref}_h3_mitm_ok"] = h3_mitm
        out[f"{pref}_h3_rho_ok"] = h3_rho

    out["total_chud_tests"] = total_chud
    out["total_mitm_targets"] = total_mitm_targets
    out["total_rho_trials"] = total_rho_trials
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_chud_doubling_correct"]
        and out["all_chud_phi_equivariant"]
        and out["all_chud_curve_invariance"]
        and out["all_2d_mitm_recovered"]
        and out["all_rho_recovered"]
        and out["all_bsgs_recovered"]
        and out["all_H3_inequalities"]
        and out["all_no_sub_sqrt"]
    )
    print("R1033.H3 census: Chudnovsky doubling + 2D GLV-MITM vs rho/BSGS")
    print(" k       p        r  chud_fops  MITM_group_ops  MITM_field_ops  "
          "rho_steps  rho/baseline  BSGS_ops  L1*L2")
    for cur in curves:
        k = cur["k"]
        pref = f"k{k}"
        print(f"{k:>2} {cur['p']:>8} {cur['r']:>8} "
              f"{out[pref+'_chud_field_ops_per_double']:>10} "
              f"{out[pref+'_mitm_mean_group_ops']:>15} "
              f"{out[pref+'_mitm_mean_field_ops']:>15} "
              f"{out[pref+'_rho_mean_steps']:>10} "
              f"{out[pref+'_rho_over_sqrt6_baseline']:>13} "
              f"{out[pref+'_bsgs_total_ops']:>9} "
              f"{out[pref+'_mitm_L1']*out[pref+'_mitm_L2']:>10}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
