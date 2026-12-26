#!/usr/bin/env python3
"""
T-9628: test S_4 Chebotarev root-splitting and curve-lift rates for
g(x1) = S_3(x1, c*x1 + d, x_R) on four prime-order curves E_i/F_p.

Pure standard library.  Determinism: one seeded Random stream per curve.
The script prints a single JSON object (last line) with all reported statistics.
"""
import json
import random
import sys
import time
from collections import Counter

N_TRIALS = 2000
SEED_BASE = 9628001

CURVES = [
    {"id": "E1", "p": 4001, "a": 1, "b": 27, "r": 4019},
    {"id": "E2", "p": 8009, "a": 1, "b": 77, "r": 7919},
    {"id": "E3", "p": 12007, "a": 1, "b": 28, "r": 12043},
    {"id": "E4", "p": 16001, "a": 1, "b": 26, "r": 15859},
]

# ---------------------------------------------------------------------------
# small finite-field polynomial utilities (coefficients low-to-high, mod p)
# ---------------------------------------------------------------------------

def ptrim(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] % p == 0:
        a.pop()
    return a


def padd(a, b, p):
    n = max(len(a), len(b))
    out = [0] * n
    for i, x in enumerate(a):
        out[i] = (out[i] + x) % p
    for i, x in enumerate(b):
        out[i] = (out[i] + x) % p
    return ptrim(out, p)


def psub(a, b, p):
    n = max(len(a), len(b))
    out = [0] * n
    for i, x in enumerate(a):
        out[i] = (out[i] + x) % p
    for i, x in enumerate(b):
        out[i] = (out[i] - x) % p
    return ptrim(out, p)


def pmul(a, b, p):
    if not a or not b:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return ptrim(out, p)


def pmod(a, b, p):
    """a mod b, b nonzero."""
    a = ptrim(a, p)
    b = ptrim(b, p)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("polynomial mod by zero")
    inv = pow(b[-1], -1, p)
    db = len(b) - 1
    while not (len(a) == 1 and a[0] == 0) and len(a) >= len(b):
        shift = len(a) - len(b)
        coeff = a[-1] * inv % p
        for i, bi in enumerate(b):
            a[shift + i] = (a[shift + i] - coeff * bi) % p
        a = ptrim(a, p)
    return a


def pdiv(a, b, p):
    """Return (quotient, remainder) for a / b."""
    a = ptrim(a, p)
    b = ptrim(b, p)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("polynomial division by zero")
    q = [0] * max(1, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    db = len(b) - 1
    while not (len(a) == 1 and a[0] == 0) and len(a) >= len(b):
        shift = len(a) - len(b)
        coeff = a[-1] * inv % p
        q[shift] = coeff
        for i, bi in enumerate(b):
            a[shift + i] = (a[shift + i] - coeff * bi) % p
        a = ptrim(a, p)
    return ptrim(q, p), a


def ppowmod(base, exp, mod, p):
    """base^exp mod mod (polynomials)."""
    result = [1]
    base = ptrim(base, p)
    while exp > 0:
        if exp & 1:
            result = pmod(pmul(result, base, p), mod, p)
        exp >>= 1
        if exp:
            base = pmod(pmul(base, base, p), mod, p)
    return result


def pder(a, p):
    return ptrim([(i + 1) * a[i + 1] % p for i in range(len(a) - 1)], p)


def pgcd(a, b, p):
    a = ptrim(a, p)
    b = ptrim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, pmod(a, b, p)
    return a


def plinear_root(f, p):
    """Root of a degree-1 polynomial [c0, c1]."""
    return (-f[0] * pow(f[1], -1, p)) % p


def cz_roots(f, p):
    """Distinct F_p roots of a squarefree polynomial f via Cantor-Zassenhaus.

    f is the gcd(g, x^p-x), hence a product of distinct linear factors.  The
    split uses a random polynomial a(x) and gcd(f, a(x)^((p-1)/2)-1); this is
    the equal-degree Cantor-Zassenhaus step for degree-1 factors.
    """
    f = ptrim(f, p)
    if len(f) <= 1:
        return []
    if len(f) == 2:
        return [plinear_root(f, p)]
    if len(f) == 3:
        # quadratic: use the discriminant, avoiding randomness
        a, b, c = f[2], f[1], f[0]
        D = (b * b - 4 * a * c) % p
        if D == 0:
            return [(-b * pow(2 * a, -1, p)) % p]
        s = sqrt_mod(D, p)
        if s is None:
            return []
        inv2a = pow(2 * a, -1, p)
        return [(-b + s) * inv2a % p, (-b - s) * inv2a % p]

    rng = random.Random(0x5A17C0DE)
    roots = []
    stack = [f]
    brute = False
    while stack:
        g = stack.pop()
        if len(g) == 1:
            continue
        if len(g) == 2:
            roots.append(plinear_root(g, p))
            continue
        if len(g) == 3:
            a, b, c = g[2], g[1], g[0]
            D = (b * b - 4 * a * c) % p
            s = sqrt_mod(D, p) if D else 0
            if s is None:
                brute = True
                break
            inv2a = pow(2 * a, -1, p)
            roots.extend([(-b + s) * inv2a % p, (-b - s) * inv2a % p])
            continue
        # general Cantor-Zassenhaus split with a random polynomial a(x)
        split = False
        for _ in range(200):
            deg = rng.randrange(1, max(2, len(g) - 1))
            a_poly = [rng.randrange(p) for _ in range(deg)]
            a_poly.append(rng.randrange(p))
            # ensure a genuinely nonconstant and nonzero
            while len(a_poly) > 1 and a_poly[-1] == 0:
                a_poly[-1] = rng.randrange(1, p)
            bp = ppowmod(a_poly, (p - 1) // 2, g, p)
            d = pgcd(g, psub(bp, [1], p), p)
            if len(d) > 1 and len(d) < len(g):
                q, _ = pdiv(g, d, p)
                stack.append(d)
                stack.append(q)
                split = True
                break
        if not split:
            brute = True
            break
    if brute:
        return sorted(set(brute_roots(f, p)))
    return sorted(set(roots))


def brute_roots(f, p):
    roots = []
    for x in range(p):
        v = 0
        for coef in reversed(f):
            v = (v * x + coef) % p
        if v == 0:
            roots.append(x)
    return roots


# ---------------------------------------------------------------------------
# elliptic curve helpers over F_p
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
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


def count_points(p, a, b):
    """#E(F_p) by the Legendre-sum formula."""
    s = 0
    for x in range(p):
        f = (x * x % p * x + a * x + b) % p
        if f:
            s += legendre(f, p)
    return p + 1 + s


def sqrt_mod(n, p):
    """Tonelli-Shanks; returns one square root or None."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b % p * b % p
        c = b * b % p
        m = i
    return r


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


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
        if y1 == 0:
            return None  # doubling a 2-torsion point
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def curve_f(x, p, a, b):
    return (x * x % p * x + a * x + b) % p


def random_generator_point(p, a, b, rng):
    """A non-identity point; used as a generator (group order is prime)."""
    for x in range(1, min(p, 1000)):
        y = sqrt_mod(curve_f(x, p, a, b), p)
        if y is not None:
            return (x, y)
    raise RuntimeError("no generator point found")


def semaev_s3_x1(x1, x2, x3, p, a, b):
    """S_3(x1, x2, x3) with all inputs as field elements."""
    t1 = (x1 - x2) ** 2 * x3 * x3
    t2 = -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
    t3 = (x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)
    return (t1 + t2 + t3) % p


def build_g(c, d, xr, p, a, b):
    """Univariate g(x1) = S_3(x1, c*x1+d, xr) in F_p[x1]."""
    X = [0, 1]
    X2 = [d % p, c % p]                 # c*x1 + d
    X3 = [xr % p]                       # constant x_R
    # (x1 - x2)^2 * x3^2
    diff = psub(X, X2, p)
    term1 = pmul(pmul(diff, diff, p), [xr * xr % p], p)
    # -2*((x1+x2)(x1*x2+a)+2b)*x3
    x12 = pmul(X, X2, p)
    x12a = padd(x12, [a % p], p)
    x1p2 = padd(X, X2, p)
    A = padd(pmul(x1p2, x12a, p), [(2 * b) % p], p)
    term2 = pmul(pmul(A, X3, p), [(-2) % p], p)
    # (x1*x2 - a)^2 - 4b(x1+x2)
    x12ma = psub(x12, [a % p], p)
    term3 = padd(pmul(x12ma, x12ma, p), psub([0], pmul([(4 * b) % p], x1p2, p), p), p)
    return ptrim(padd(padd(term1, term2, p), term3, p), p)


def relation_hits(x1, c, d, xr, yr, p, a, b):
    """Return the set of relations among addR/addM/subR/subM that hold, or None
    if either x-coordinate is a non-residue (no F_p point).

    Labels: addR = P1+P2=R, addM = P1+P2=-R,
            subR = P1-P2=R, subM = P1-P2=-R.
    """
    x2 = (c * x1 + d) % p
    f1 = curve_f(x1, p, a, b)
    f2 = curve_f(x2, p, a, b)
    if f1 == 0:
        y1 = 0
    else:
        y1 = sqrt_mod(f1, p)
        if y1 is None:
            return None
    if f2 == 0:
        y2 = 0
    else:
        y2 = sqrt_mod(f2, p)
        if y2 is None:
            return None
    R = (xr, yr)
    Rneg = (xr, (-yr) % p)
    hits = set()
    for P1 in ((x1, y1), (x1, (-y1) % p)):
        for P2 in ((x2, y2), (x2, (-y2) % p)):
            if ec_add(P1, P2, p, a) in (R, Rneg):
                hits.add("addR" if ec_add(P1, P2, p, a) == R else "addM")
            if ec_add(P1, neg(P2, p), p, a) in (R, Rneg):
                hits.add("subR" if ec_add(P1, neg(P2, p), p, a) == R else "subM")
    return hits


def analyze_curve(curve, n_trials, seed):
    p, a, b, r = curve["p"], curve["a"], curve["b"], curve["r"]
    rng = random.Random(seed)
    G = random_generator_point(p, a, b, rng)
    hist = [0] * 5
    total_roots = 0
    valid_roots = 0
    bad_lift = 0
    add_roots = 0
    sub_roots = 0
    char_counts = Counter()
    rel_counts = Counter()
    sample_roots = []
    t0 = time.time()
    for _ in range(n_trials):
        # random R in E(F_p) \ {O}; since |E| = r is prime, kG is uniform
        k = rng.randrange(1, r)
        R = ec_mul(k, G, p, a)
        if R is None:
            continue
        xr, yr = R
        c = rng.randrange(1, p)
        d = rng.randrange(p)
        g = build_g(c, d, xr, p, a, b)
        # exact distinct roots: gcd(g, x^p - x), then Cantor-Zassenhaus
        xp_mod_g = ppowmod([0, 1], p, g, p)
        h = pgcd(g, psub(xp_mod_g, [0, 1], p), p)
        roots = cz_roots(h, p)
        hist[len(roots)] += 1
        total_roots += len(roots)
        if len(sample_roots) < 5:
            sample_roots.append((xr, c, d, len(roots)))
        for x1 in roots:
            x2 = (c * x1 + d) % p
            f1 = curve_f(x1, p, a, b)
            f2 = curve_f(x2, p, a, b)
            ch = (0 if f1 == 0 else (1 if pow(f1, (p - 1) // 2, p) == 1 else -1),
                  0 if f2 == 0 else (1 if pow(f2, (p - 1) // 2, p) == 1 else -1))
            char_counts[ch] += 1
            hits = relation_hits(x1, c, d, xr, yr, p, a, b)
            if hits is None or not hits:
                bad_lift += 1
            else:
                valid_roots += 1
                if hits & {"addR", "addM"}:
                    add_roots += 1
                if hits & {"subR", "subM"}:
                    sub_roots += 1
                rel_counts[tuple(sorted(hits))] += 1
    elapsed = time.time() - t0
    mean_roots = sum(k * hist[k] for k in range(5)) / n_trials
    rG = ec_mul(r, G, p, a)
    r1G = ec_mul(r - 1, G, p, a)
    scalar_order_certified = (rG is None and r1G is not None)
    nonsingular = ((4 * a ** 3 + 27 * b ** 2) % p) != 0
    return {
        "curve": curve["id"],
        "p": p,
        "a": a,
        "b": b,
        "claimed_order_r": r,
        "is_prime_r": is_prime(r),
        "counted_order": count_points(p, a, b),
        "order_matches_claim": count_points(p, a, b) == r,
        "scalar_order_certified": scalar_order_certified,
        "nonsingular": nonsingular,
        "non_anomalous": (r % p) != 0,
        "trials": n_trials,
        "hist_root_counts": {str(k): hist[k] for k in range(5)},
        "freq_root_counts": {str(k): hist[k] / n_trials for k in range(5)},
        "mean_root_count": mean_roots,
        "total_roots": total_roots,
        "valid_lift_roots": valid_roots,
        "invalid_lift_roots": bad_lift,
        "lift_rate": (valid_roots / total_roots) if total_roots else None,
        "full_lift_rate": (valid_roots / total_roots) if total_roots else None,
        "addition_only_roots": add_roots,
        "subtraction_only_roots": sub_roots,
        "addition_only_rate": (add_roots / total_roots) if total_roots else None,
        "subtraction_only_rate": (sub_roots / total_roots) if total_roots else None,
        "char_pairs": {f"{ch[0]},{ch[1]}": char_counts[ch] for ch in sorted(char_counts)},
        "relation_counts": {str(k): rel_counts[k] for k in rel_counts},
        "elapsed_s": elapsed,
        "sample_trials": sample_roots,
    }


def main():
    t00 = time.time()
    curves_out = []
    all_ok = True
    for i, curve in enumerate(CURVES):
        res = analyze_curve(curve, N_TRIALS, SEED_BASE + i)
        curves_out.append(res)
        if not (res["is_prime_r"] and res["order_matches_claim"] and res["non_anomalous"]
                and res["scalar_order_certified"] and res["nonsingular"]):
            all_ok = False
    # aggregate over all four curves
    total_trials = sum(c["trials"] for c in curves_out)
    total_roots = sum(c["total_roots"] for c in curves_out)
    valid_roots = sum(c["valid_lift_roots"] for c in curves_out)
    add_roots = sum(c["addition_only_roots"] for c in curves_out)
    sub_roots = sum(c["subtraction_only_roots"] for c in curves_out)
    agg_hist = {str(k): sum(c["hist_root_counts"][str(k)] for c in curves_out) for k in range(5)}
    agg_freq = {str(k): agg_hist[str(k)] / total_trials for k in range(5)}
    agg_mean = sum(k * agg_hist[str(k)] for k in range(5)) / total_trials
    aggregate = {
        "total_trials": total_trials,
        "hist_root_counts": agg_hist,
        "freq_root_counts": agg_freq,
        "mean_root_count": agg_mean,
        "total_roots": total_roots,
        "valid_lift_roots": valid_roots,
        "lift_rate": (valid_roots / total_roots) if total_roots else None,
        "full_lift_rate": (valid_roots / total_roots) if total_roots else None,
        "addition_only_roots": add_roots,
        "subtraction_only_roots": sub_roots,
        "addition_only_rate": (add_roots / total_roots) if total_roots else None,
        "subtraction_only_rate": (sub_roots / total_roots) if total_roots else None,
    }
    # pre-registered comparison against the S_4 Chebotarev baseline
    baseline = {"0": 3 / 8, "1": 1 / 3, "2": 1 / 4, "3": 0.0, "4": 1 / 24}
    max_freq_dev = max(abs(agg_freq[str(k)] - baseline[str(k)]) for k in range(5))
    mean_ok = abs(agg_mean - 1.0) <= 0.05
    freq_ok = max_freq_dev <= 0.03
    lift_ok = aggregate["lift_rate"] is not None and abs(aggregate["lift_rate"] - 0.5) <= 0.05
    chebotarev_ok = mean_ok and freq_ok
    verdict = "supports" if (all_ok and chebotarev_ok and lift_ok) else "refutes"
    out = {
        "ok": all_ok,
        "task": "T-9628",
        "n_trials_per_curve": N_TRIALS,
        "seed_base": SEED_BASE,
        "curves": curves_out,
        "aggregate": aggregate,
        "baseline_chebotarev": baseline,
        "max_freq_deviation": max_freq_dev,
        "mean_root_count_ok": mean_ok,
        "freq_ok": freq_ok,
        "chebotarev_ok": chebotarev_ok,
        "lift_rate_ok": lift_ok,
        "mixed_chebotarev_supports_lift_refuted": (all_ok and chebotarev_ok and not lift_ok),
        "verdict": verdict,
        "total_elapsed_s": time.time() - t00,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()