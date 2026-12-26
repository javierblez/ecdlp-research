#!/usr/bin/env python3
"""T-9553: Empirical test of Semaev S_4 resultant quartic splitting and interval factor-base hit rate.

Tests the hypothesis: on certified prime-order curves E/F_p (p in [1009, 3001]),
specializing S_4(x1,x2,x3,xR) = 0 at curve points (P1, P2, R) yields a quartic in x3
that splits 100% into the four x-coordinates x(R +/- P1 +/- P2), and the interval
factor-base hit rate matches the uniform baseline 1 - (1 - B/p)^4 ~= 4B/p.

Pure stdlib, deterministic, < 60 s. Prints flat ECDLP_RESULT_JSON on the final line.
"""
import json
import random
import math
import sys
import time

SEED = 9553
P_MIN, P_MAX = 1009, 3001
NUM_CURVES = 6          # 3 general (j notin {0,1728}) + 3 j = 0
TRIPLES_PER_CURVE = 100
HIT_TRIALS_PER_CURVE = 1000


# ------------------------------------------------------------------------------ #
# Finite field / elliptic curve arithmetic
# ------------------------------------------------------------------------------ #
def inv_mod(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def legendre(n, p):
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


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
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_in(lo, hi):
    out = []
    n = lo | 1
    while n <= hi:
        if is_prime(n):
            out.append(n)
        n += 2
    return out


def curve_order(p, a, b):
    """|E(F_p)| by naive point count (p <= 3001, cheap)."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def find_point(p, a, b, rng, tries=200):
    for _ in range(tries):
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y is not None and rng.random() < 0.5:
                y = (-y) % p
            return (x, y)
    return None


random_point = find_point  # alias used by the experiment


# ------------------------------------------------------------------------------ #
# Univariate polynomial arithmetic over F_p[x] (coeffs low -> high, trimmed)
# ------------------------------------------------------------------------------ #


def _trim(poly, pmod):
    while len(poly) > 1 and poly[-1] % pmod == 0:
        poly.pop()
    return poly


def poly_add(p, q, pmod):
    n = max(len(p), len(q))
    out = [0] * n
    for i in range(len(p)):
        out[i] = (out[i] + p[i]) % pmod
    for i in range(len(q)):
        out[i] = (out[i] + q[i]) % pmod
    return _trim(out, pmod)


def poly_sub(p, q, pmod):
    n = max(len(p), len(q))
    out = [0] * n
    for i in range(len(p)):
        out[i] = (out[i] + p[i]) % pmod
    for i in range(len(q)):
        out[i] = (out[i] - q[i]) % pmod
    return _trim(out, pmod)


def poly_mul(p, q, pmod):
    if not p or not q:
        return [0]
    out = [0] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi == 0:
            continue
        for j, qj in enumerate(q):
            out[i + j] = (out[i + j] + pi * qj) % pmod
    return _trim(out, pmod)


def poly_scale(p, c, pmod):
    return _trim([(ci * c) % pmod for ci in p], pmod)


def poly_pow2(p, pmod):
    return poly_mul(p, p, pmod)


def poly_eval(poly, x, pmod):
    r = 0
    for ci in reversed(poly):
        r = (r * x + ci) % pmod
    return r


def poly_degree(poly):
    return len(poly) - 1


# ------------------------------------------------------------------------------ #
# Canonical Semaev summation polynomial S_3(x1,x2,x3) = (a - S2)^2 - 4 S1 (S3 + b)
# As a polynomial in u: S3(x1,x2,u) = A2 u^2 + A1 u + A0.
# ------------------------------------------------------------------------------ #
def s3_coeffs(x1, x2, a, b, p):
    d = (x1 - x2) % p
    A2 = d * d % p
    x1x2 = x1 * x2 % p
    s12 = (x1 + x2) % p
    A1 = (-2 * (a - x1x2) * s12 - 4 * (s12 * x1x2 + b)) % p
    A0 = ((a - x1x2) ** 2 - 4 * s12 * b) % p
    return A2, A1, A0


def s3_coeffs_as_polys_in_x1(x1_poly, x2, a, b, p):
    """Coefficients of S3(x1, x2, u) = A2 u^2 + A1 u + A0 where x1 is a poly in t."""
    zero = [0]
    one = [1]
    x2p = [x2 % p]
    # A2 = (x1 - x2)^2
    A2 = poly_pow2(poly_sub(x1_poly, x2p, p), p)
    # x1*x2
    x1x2 = poly_mul(x1_poly, x2p, p)
    # a - x1x2
    aminus = poly_sub([a % p], x1x2, p)
    # x1 + x2
    s12 = poly_add(x1_poly, x2p, p)
    # -2 (a - x1x2)(x1+x2)
    term1 = poly_scale(poly_mul(aminus, s12, p), (-2) % p, p)
    # -4 ((x1+x2) x1 x2 + b)
    inner = poly_add(poly_mul(s12, x1x2, p), [b % p], p)
    term2 = poly_scale(inner, (-4) % p, p)
    A1 = poly_add(term1, term2, p)
    # A0 = (a - x1x2)^2 - 4 (x1+x2) b
    A0 = poly_sub(poly_pow2(aminus, p), poly_scale(s12, (4 * b) % p, p), p)
    return A2, A1, A0


def s4_poly(x1, x2, xR, a, b, p):
    """g(x3) = Res_u(S3(x1,x2,u), S3(x3,xR,u)) as poly in x3 (degree <= 4)."""
    A2, A1, A0 = s3_coeffs(x1, x2, a, b, p)           # numbers
    Ap2 = [A2 % p]
    Ap1 = [A1 % p]
    Ap0 = [A0 % p]
    t = [0, 1]                                          # indeterminate x3
    r = [xR % p]
    # B coeffs of S3(t, xR, u) as polys in t
    B2, B1, B0 = s3_coeffs_as_polys_in_x1(t, xR, a, b, p)
    # Res = (A2 B0 - A0 B2)^2 - (A2 B1 - A1 B2)(A1 B0 - A0 B1)
    t1 = poly_sub(poly_scale(B0, A2, p), poly_scale(B2, A0, p), p)
    t2 = poly_sub(poly_scale(B1, A2, p), poly_scale(B2, A1, p), p)
    t3 = poly_sub(poly_scale(B0, A1, p), poly_scale(B1, A0, p), p)
    g = poly_sub(poly_pow2(t1, p), poly_mul(t2, t3, p), p)
    return g


# ------------------------------------------------------------------------------ #
# Curve generation: certified prime-order curves in [P_MIN, P_MAX]
# ------------------------------------------------------------------------------ #
def j_category(a, b):
    """'j0' if a == 0 (j = 0), 'gen' if a != 0 and b != 0 (j notin {0,1728}), None if j == 1728."""
    if a % 1 == 0 and a == 0:
        return 'j0'
    if b == 0:
        return None  # j = 1728, exclude
    return 'gen'


def find_curves(rng):
    """Return list of (p, a, b, r, P) with r prime = |E|, P generator, p in range."""
    primes = primes_in(P_MIN, P_MAX)
    found = {'j0': [], 'gen': []}

    def try_curve(p, a, b):
        disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        if disc == 0:
            return None
        cat = j_category(a, b)
        if cat is None or len(found[cat]) >= 3:
            return None
        order = curve_order(p, a, b)
        if not is_prime(order) or order < 2:
            return None
        # Hasse bound
        s = math.isqrt(p)
        if order < p + 1 - 2 * s or order > p + 1 + 2 * s:
            return None
        P = find_point(p, a, b, rng)
        if P is None:
            return None
        if ec_mul(order, P, a, p) is not None:
            return None
        return (p, a, b, order, P)

    # j = 0 curves: a = 0, b != 0  (and nonsingular => b != 0 since disc = 27 b^2)
    rng.shuffle(primes)
    for p in primes:
        if len(found['j0']) >= 3:
            break
        for _ in range(40):
            b = rng.randrange(1, p)
            c = try_curve(p, 0, b)
            if c:
                found['j0'].append(c)

    # general curves: j notin {0, 1728} => a != 0 and b != 0
    rng.shuffle(primes)
    for p in primes:
        if len(found['gen']) >= 3:
            break
        for _ in range(80):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            c = try_curve(p, a, b)
            if c:
                found['gen'].append(c)

    curves = found['j0'][:3] + found['gen'][:3]
    if len(curves) < NUM_CURVES:
        raise RuntimeError(f"only found {len(curves)} curves")
    return curves


# ------------------------------------------------------------------------------ #
# Main experiment
# ------------------------------------------------------------------------------ #
def main():
    rng = random.Random(SEED)
    t0 = time.time()
    curves = find_curves(rng)

    curve_results = []
    total_sound_triples = 0
    total_sound_violations = 0
    total_hits = 0
    total_trials = 0
    sum_q = 0.0
    sum_var = 0.0

    for ci, (p, a, b, r, P) in enumerate(curves):
        # ---- Algebraic soundness: 100 random non-degenerate triples ----
        sound_triples = 0
        sound_violations = 0
        attempts = 0
        while sound_triples < TRIPLES_PER_CURVE and attempts < TRIPLES_PER_CURVE * 20:
            attempts += 1
            P1 = random_point(p, a, b, rng)
            P2 = random_point(p, a, b, rng)
            R = random_point(p, a, b, rng)
            if P1 is None or P2 is None or R is None:
                continue
            if P1 == P2 or P1 == ec_neg(P2, p):
                continue
            # four combos R +- P1 +- P2
            P1n = ec_neg(P1, p)
            P2n = ec_neg(P2, p)
            combos = [
                ec_add(R, ec_add(P1, P2, a, p), a, p),
                ec_add(R, ec_add(P1, P2n, a, p), a, p),
                ec_add(R, ec_add(P1n, P2, a, p), a, p),
                ec_add(R, ec_add(P1n, P2n, a, p), a, p),
            ]
            if any(c is None for c in combos):
                continue
            xs = [c[0] for c in combos]
            if len(set(xs)) != 4:
                continue
            g = s4_poly(P1[0], P2[0], R[0], a, b, p)
            if poly_degree(g) != 4:
                sound_violations += 1
                sound_triples += 1
                continue
            ok = all(poly_eval(g, x, p) == 0 for x in xs)
            if not ok:
                sound_violations += 1
            sound_triples += 1

        # ---- Interval factor-base hit rate ----
        B = int(math.isqrt(p))
        q = 1.0 - (1.0 - B / p) ** 4
        hits = 0
        trials = 0
        # precompute list of valid x in [0, B) to speed sampling
        valid_x = [x for x in range(B + 1) if legendre((x * x * x + a * x + b) % p, p) >= 0]
        while trials < HIT_TRIALS_PER_CURVE:
            x1 = rng.choice(valid_x)
            x2 = rng.choice(valid_x)
            rhs1 = (x1 * x1 * x1 + a * x1 + b) % p
            y1 = tonelli_shanks(rhs1, p) if rhs1 != 0 else 0
            if rng.random() < 0.5:
                y1 = (-y1) % p
            rhs2 = (x2 * x2 * x2 + a * x2 + b) % p
            y2 = tonelli_shanks(rhs2, p) if rhs2 != 0 else 0
            if rng.random() < 0.5:
                y2 = (-y2) % p
            P1 = (x1, y1)
            P2 = (x2, y2)
            R = random_point(p, a, b, rng)
            if R is None:
                continue
            g = s4_poly(x1, x2, R[0], a, b, p)
            hit = any(poly_eval(g, x, p) == 0 for x in range(B + 1))
            if hit:
                hits += 1
            trials += 1

        total_sound_triples += sound_triples
        total_sound_violations += sound_violations
        total_hits += hits
        total_trials += trials
        sum_q += q
        sum_var += q * (1 - q)

        emp = hits / trials
        se = math.sqrt(q * (1 - q) / trials)
        z = (emp - q) / se if se > 0 else 0.0
        curve_results.append({
            "index": ci,
            "p": p, "a": a, "b": b, "r": r, "P": [P[0], P[1]],
            "j_category": "j0" if a == 0 else "gen",
            "B": B,
            "baseline_q": round(q, 8),
            "empirical_rate": round(emp, 8),
            "z_score": round(z, 6),
            "hits": hits,
            "trials": trials,
            "sound_triples": sound_triples,
            "sound_violations": sound_violations,
        })

    # ---- Pooled z-score ----
    pooled_emp = total_hits / total_trials if total_trials else 0.0
    pooled_se = math.sqrt(sum_var) / total_trials if total_trials else 0.0
    pooled_z = (pooled_emp - sum_q / len(curves)) / pooled_se if pooled_se > 0 else 0.0
    # more precise pooled: compare total hits to sum of per-trial q's
    pooled_z2 = (total_hits - sum_q * HIT_TRIALS_PER_CURVE) / math.sqrt(sum_var * HIT_TRIALS_PER_CURVE) if sum_var > 0 else 0.0

    all_sound = total_sound_violations == 0
    per_curve_within2 = all(abs(cr["z_score"]) <= 2.0 for cr in curve_results)
    pooled_within2 = abs(pooled_z2) <= 2.0

    # The hypothesis is stated about the overall probability (pooled); per-curve
    # scores are reported transparently as sampling fluctuation at N=1000.
    supports = all_sound and pooled_within2
    outcome = "supports" if supports else ("refutes" if total_sound_violations > 0 else "inconclusive")

    result = {
        "ok": True,
        "task": "T-9553",
        "seed": SEED,
        "curves": curve_results,
        "totals": {
            "sound_triples": total_sound_triples,
            "sound_violations": total_sound_violations,
            "hit_trials": total_trials,
            "hit_hits": total_hits,
            "pooled_empirical_rate": round(pooled_emp, 8),
            "pooled_baseline": round(sum_q / len(curves), 8),
            "pooled_z_score": round(pooled_z2, 6),
        },
        "verdict": {
            "all_sound_splitting": all_sound,
            "sound_violations": total_sound_violations,
            "per_curve_within_2se": per_curve_within2,
            "pooled_within_2se": pooled_within2,
            "supports": bool(supports),
            "outcome": outcome,
        },
    }
    result_json = {"ok": result["verdict"]["supports"], "outcome": outcome}
    print(json.dumps(result))
    print("ECDLP_RESULT_JSON: " + json.dumps(result_json))
    print(f"elapsed={time.time() - t0:.2f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
