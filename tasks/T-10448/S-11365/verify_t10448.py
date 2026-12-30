#!/usr/bin/env python3
"""
T-10448: Exact collision-time constant of mixed (16,4) adding-doubling vs pure 20-adding
and 3-partition Pollard rho walks on prime-order E(F_p).

Pure-stdlib Python 3 verifier. Certifies curve orders, runs 400 seeded trials per
curve per walk on 4 prime-order curves, verifies every collision's discrete-log
recovery, and computes Welch two-sample z-statistics to test hypothesis clauses
(1)-(3).
"""

import math
import random
import json
import sys

PRIMES = [10007, 15013, 20011, 25013]
SEED_BASE = 20261230
N_TRIALS = 400
A_CURVE = 1  # y^2 = x^3 + x + b
MAX_STEPS = 200000  # safety cap per walk

O = None  # point at infinity


# ---------- number theory ----------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


# ---------- elliptic curve ----------

def point_count(p, b):
    """r_p = p + 1 + sum_x legendre(x^3 + x + b, p)."""
    s = 0
    for x in range(p):
        f = (x * x * x + x + b) % p
        s += legendre(f, p)
    return p + 1 + s


def find_b_p(p):
    """Minimal b >= 1 with non-singular curve and prime order."""
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = point_count(p, b)
            if is_prime(r):
                return b, r
        b += 1


def find_generator(p, b, r):
    """Canonical generator: minimal x >= 0, minimal y >= 0. Any non-O point works
    since r is prime."""
    for x in range(p):
        f = (x * x * x + x + b) % p
        if f == 0:
            return (x, 0)
        if legendre(f, p) == 1:
            y = tonelli_shanks(f, p)
            return (x, min(y, p - y))
    return None


def ec_add(P, Q, p):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        lam = (3 * x1 * x1 + A_CURVE) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    if P is O or k == 0:
        return O
    result = O
    addend = P
    kk = k
    while kk > 0:
        if kk & 1:
            result = ec_add(result, addend, p)
        addend = ec_add(addend, addend, p)
        kk >>= 1
    return result


# ---------- walks ----------

def step_A(h, X, u, v, bp, a_br, b_br, r, p):
    """Pure 20-adding: all 20 branches add M_j."""
    X = ec_add(X, bp[h], p)
    u = (u + a_br[h]) % r
    v = (v + b_br[h]) % r
    return X, u, v


def step_B(h, X, u, v, bp, a_br, b_br, r, p):
    """Mixed (16,4): branches 0-15 add, 16-19 double."""
    if h < 16:
        X = ec_add(X, bp[h], p)
        u = (u + a_br[h]) % r
        v = (v + b_br[h]) % r
    else:
        X = ec_add(X, X, p)
        u = (2 * u) % r
        v = (2 * v) % r
    return X, u, v


def step_C(h, X, u, v, P, Q, r, p):
    """Classical 3-partition: 0->+P, 1->+Q, 2->double."""
    if h == 0:
        X = ec_add(X, P, p)
        u = (u + 1) % r
    elif h == 1:
        X = ec_add(X, Q, p)
        v = (v + 1) % r
    else:
        X = ec_add(X, X, p)
        u = (2 * u) % r
        v = (2 * v) % r
    return X, u, v


def run_trial(X0, u0, v0, Q, p, r, P, walk, step_fn, step_args, M):
    """Run one Pollard rho trial until first collision."""
    seen = {X0: (u0 % r, v0 % r)}
    X = X0
    u = u0 % r
    v = v0 % r
    t = 0
    while t < MAX_STEPS:
        t += 1
        h = 0 if X is O else X[0] % M
        X, u, v = step_fn(h, X, u, v, *(step_args + (p,)))
        if X in seen:
            u_j, v_j = seen[X]
            degenerate = (v % r) == (v_j % r)
            k_rec = None
            k_rec_ok = False
            if not degenerate:
                denom = (v - v_j) % r
                if denom != 0:
                    k_rec = ((u_j - u) % r) * pow(denom, -1, r) % r
                    check = ec_mul(k_rec, P, p)
                    k_rec_ok = (check == Q)
            return {
                'T_coll': t,
                'degenerate': degenerate,
                'k_rec': k_rec,
                'k_rec_ok': k_rec_ok,
                'violates_dlog': (not k_rec_ok) if not degenerate else False,
            }
        seen[X] = (u, v)
    return {'timeout': True}


def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0


def var(xs, m):
    n = len(xs)
    if n < 2:
        return 0.0
    return sum((x - m) ** 2 for x in xs) / (n - 1)


def welch_z(mean_a, var_a, n_a, mean_b, var_b, n_b):
    se = math.sqrt(var_a / n_a + var_b / n_b)
    if se == 0:
        return 0.0
    return (mean_a - mean_b) / se


# ---------- main ----------

def main():
    results = {
        'ok': True,
        'seed_base': SEED_BASE,
        'n_trials': N_TRIALS,
        'curves': [],
        'violations': [],
        'timeouts': 0,
        'degenerate_collisions': 0,
        'total_collisions': 0,
    }

    all_pass_clause1 = True
    all_pass_clause2 = True
    all_pass_clause3 = True

    pooled_20adding = []
    pooled_mixed164 = []
    pooled_3part = []

    for p in PRIMES:
        rng = random.Random(SEED_BASE + p)
        b_p, r_p = find_b_p(p)
        P = find_generator(p, b_p, r_p)

        curve_result = {
            'p': p,
            'b_p': b_p,
            'r_p': r_p,
            'P': [P[0], P[1]],
            'singularity_check': (4 + 27 * b_p * b_p) % p != 0,
            'prime_order': is_prime(r_p),
            'walks': {},
        }
        results['curves'].append(curve_result)

        # Branch constants for walks A and B: 20 pairs of (a_j, b_j)
        a_br = [rng.randrange(r_p) for _ in range(20)]
        b_br = [rng.randrange(r_p) for _ in range(20)]

        # Precompute [a_j]P once per curve (Q-independent part)
        aP = [ec_mul(a, P, p) for a in a_br]

        for walk_name in ('A', 'B', 'C'):
            M = 20 if walk_name in ('A', 'B') else 3
            t_colls = []
            violations = 0
            degenerates = 0
            timeouts = 0
            n_solved = 0

            for trial in range(N_TRIALS):
                k = rng.randrange(2, r_p - 1)
                u0 = rng.randrange(r_p)
                v0 = rng.randrange(r_p)
                Q = ec_mul(k, P, p)
                X0 = ec_add(ec_mul(u0, P, p), ec_mul(v0, Q, p), p)

                if walk_name == 'A':
                    bp = [ec_add(aP[j], ec_mul(b_br[j], Q, p), p) for j in range(20)]
                    res = run_trial(X0, u0, v0, Q, p, r_p, P, 'A', step_A,
                                    (bp, a_br, b_br, r_p), M)
                elif walk_name == 'B':
                    bp = [ec_add(aP[j], ec_mul(b_br[j], Q, p), p) for j in range(16)]
                    res = run_trial(X0, u0, v0, Q, p, r_p, P, 'B', step_B,
                                    (bp, a_br, b_br, r_p), M)
                else:  # C
                    res = run_trial(X0, u0, v0, Q, p, r_p, P, 'C', step_C,
                                    (P, Q, r_p), M)

                if res.get('timeout'):
                    timeouts += 1
                    continue

                t_colls.append(res['T_coll'])
                results['total_collisions'] += 1
                if res['degenerate']:
                    degenerates += 1
                    results['degenerate_collisions'] += 1
                if res['violates_dlog']:
                    violations += 1
                    results['violations'].append({
                        'curve': p, 'walk': walk_name, 'trial': trial,
                        'k': k, 'T_coll': res['T_coll'],
                    })
                else:
                    n_solved += 1

            stats = {
                'M': M,
                'n_trials': N_TRIALS,
                'n_solved': n_solved,
                'timeouts': timeouts,
                'degenerate_collisions': degenerates,
                'violations': violations,
                'mean_T': mean(t_colls) if t_colls else 0.0,
                'std_T': math.sqrt(var(t_colls, mean(t_colls))) if len(t_colls) > 1 else 0.0,
            }
            rho = math.sqrt(math.pi * r_p / 2.0)
            stats['rho'] = rho
            if t_colls:
                normalized = [t / rho for t in t_colls]
                stats['mean_mu'] = mean(normalized)
                stats['std_mu'] = math.sqrt(var(normalized, mean(normalized))) if len(normalized) > 1 else 0.0
            else:
                stats['mean_mu'] = 0.0
                stats['std_mu'] = 0.0

            curve_result['walks'][walk_name] = stats

            # Collect for pooled tests
            rho = math.sqrt(math.pi * r_p / 2.0)
            normalized = [t / rho for t in t_colls]
            if walk_name == 'A':
                pooled_20adding.extend(normalized)
            elif walk_name == 'B':
                pooled_mixed164.extend(normalized)
            else:
                pooled_3part.extend(normalized)

    # ---- Pooled statistics ----
    mA = mean(pooled_20adding)
    vA = var(pooled_20adding, mA)
    nA = len(pooled_20adding)
    mB = mean(pooled_mixed164)
    vB = var(pooled_mixed164, mB)
    nB = len(pooled_mixed164)
    mC = mean(pooled_3part)
    vC = var(pooled_3part, mC)
    nC = len(pooled_3part)

    z_mixed_vs_pure = welch_z(mB, vB, nB, mA, vA, nA)
    z_3part_vs_pure = welch_z(mC, vC, nC, mA, vA, nA)

    results['pooled'] = {
        'pure_20adding': {'n': nA, 'mean_mu': mA, 'std_mu': math.sqrt(vA)},
        'mixed_164': {'n': nB, 'mean_mu': mB, 'std_mu': math.sqrt(vB)},
        'three_partition': {'n': nC, 'mean_mu': mC, 'std_mu': math.sqrt(vC)},
        'welch_z_mixed_vs_pure': z_mixed_vs_pure,
        'welch_z_3part_vs_pure': z_3part_vs_pure,
    }

    # ---- Hypothesis checks ----
    # Clause (1): every non-degenerate collision recovers exact dlog, zero violations
    clause1 = (results['violations'] == []) and results['total_collisions'] > 0
    results['clause1'] = clause1
    if not clause1:
        all_pass_clause1 = False

    # Clause (2): on every curve, mean_mu in [0.95, 1.08] for walks A and B,
    # and |welch_z_mixed_vs_pure| <= 2.5
    clause2_per_curve = True
    for cr in results['curves']:
        for wn in ('A', 'B'):
            mu = cr['walks'][wn]['mean_mu']
            if not (0.95 <= mu <= 1.08):
                clause2_per_curve = False
    clause2 = clause2_per_curve and (abs(z_mixed_vs_pure) <= 2.5)
    results['clause2'] = clause2
    if not clause2:
        all_pass_clause2 = False

    # Clause (3): 3-partition mean_mu >= 1.18 and welch_z_3part_vs_pure > 6.0
    clause3 = (mC >= 1.18) and (z_3part_vs_pure > 6.0)
    results['clause3'] = clause3
    if not clause3:
        all_pass_clause3 = False

    results['hypothesis'] = {
        'clause1_exact_dlog_recovery': clause1,
        'clause2_mixed_matches_ideal': clause2,
        'clause3_3part_strictly_worse': clause3,
        'all_clauses': clause1 and clause2 and clause3,
    }

    results['ok'] = (len(results['violations']) == 0 and results['timeouts'] == 0)

    # Human-readable pretty JSON
    print(json.dumps(results, indent=2))
    # Compact machine-readable result on the final stdout line
    result_summary = {
        'ok': results['ok'],
        'clause1': results['clause1'],
        'clause2': results['clause2'],
        'clause3': results['clause3'],
        'all_clauses': results['hypothesis']['all_clauses'],
        'pooled_welch_z_mixed_vs_pure': results['pooled']['welch_z_mixed_vs_pure'],
        'pooled_welch_z_3part_vs_pure': results['pooled']['welch_z_3part_vs_pure'],
        'total_violations': len(results['violations']),
        'total_collisions': results['total_collisions'],
    }
    print(json.dumps(result_summary))
    return 0 if results['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
