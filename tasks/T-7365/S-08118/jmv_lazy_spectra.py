import math
import json
import os
import random
import time

# Avoid OpenBLAS thread oversubscription/spin on small matrices.
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np
from math import gcd, isqrt


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13):
        if n % q == 0:
            return n == q
    i = 17
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def reduce_form(a, b, c):
    while True:
        if not (-a < b <= a):
            k = (a - b) // (2 * a)
            c = a * k * k + b * k + c
            b = b + 2 * a * k
        if a > c:
            a, b, c = c, -b, a
            continue
        if a == c and b < 0:
            b = -b
        if -a < b <= a and a <= c:
            return (a, b, c)


def compose_cohen(f, g, D):
    a1, b1, c1 = f
    a2, b2, c2 = g
    if a1 > a2:
        a1, b1, c1, a2, b2, c2 = a2, b2, c2, a1, b1, c1
    s = (b1 + b2) // 2
    n = b2 - s
    if a2 % a1 == 0:
        y1 = 0
        d = a1
    else:
        d, u, v = egcd(a2, a1)
        y1 = u
    if s % d == 0:
        y2 = -1
        x2 = 0
        d = d
    else:
        d2, x2, y2 = egcd(s, d)
        d = d2
        y2 = -y2
    v1 = a1 // d
    v2 = a2 // d
    r = (y1 * y2 * n - x2 * c2) % v1
    b = b2 + 2 * v2 * r
    a = v1 * v2
    c = (c2 * d + r * (b2 + v2 * r)) // v1
    return reduce_form(a, b, c)


def inverse(f):
    a, b, c = f
    return reduce_form(a, -b, c)


def reduced_forms(D):
    forms = []
    amax = isqrt(-D // 3)
    for a in range(1, amax + 1):
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a) != 0:
                continue
            c = (b * b - D) // (4 * a)
            if c < a:
                continue
            if a == c and b < 0:
                continue
            if gcd(gcd(a, abs(b)), c) != 1:
                continue
            forms.append((a, b, c))
    return forms


def raw_prime_form(l, D):
    for b in range(0, l + 1):
        if (b * b - D) % (4 * l) == 0 and (b * b - D) // (4 * l) > 0:
            c = (b * b - D) // (4 * l)
            if b * b - 4 * l * c == D:
                return (l, b, c)
    return None


def prime_form(l, D):
    raw = raw_prime_form(l, D)
    if raw is None:
        return None
    return reduce_form(*raw)


def legendre(n, l):
    r = pow(n % l, (l - 1) // 2, l)
    return 0 if r == 0 else (1 if r == 1 else -1)


def small_split_primes(D, k):
    out = []
    l = 3
    while len(out) < k:
        if is_prime(l) and D % l != 0 and legendre(D, l) == 1:
            out.append(l)
        l += 2
    return out


def count_points(p, a, b, qr):
    x = np.arange(p, dtype=np.int64)
    f = (x * x % p * x + a * x + b) % p
    chi = qr[f]
    return p + 1 + int(chi.sum())


def qr_table(p):
    t = -np.ones(p, dtype=np.int64)
    y = np.arange(1, p, dtype=np.int64)
    t[(y * y) % p] = 1
    t[0] = 0
    return t


def gen_curves(seed, n):
    rng = random.Random(seed)
    curves = []
    tried = 0
    while len(curves) < n:
        bits = rng.choice([16, 17, 18, 19, 20])
        p = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if not is_prime(p) or p <= 3:
            continue
        qr = qr_table(p)
        for _ in range(4):
            a = rng.randrange(p)
            b = rng.randrange(p)
            if (4 * a ** 3 + 27 * b * b) % p == 0:
                continue
            tried += 1
            r = count_points(p, a, b, qr)
            if not is_prime(r):
                continue
            t = p + 1 - r
            D = t * t - 4 * p
            if D >= 0 or r == p:
                continue
            h = len(reduced_forms(D))
            if 25 <= h <= 350:
                curves.append(dict(p=p, a=a, b=b, r=r, t=t, D=D, h=h))
                break
    return curves, tried


def build_cayley(D, k):
    forms = sorted(reduced_forms(D))
    idx = {f: i for i, f in enumerate(forms)}
    h = len(forms)
    ls = small_split_primes(D, k)
    gens = []
    norm_checks = 0
    raw_norm_checks = 0
    for l in ls:
        raw = raw_prime_form(l, D)
        assert raw is not None
        assert raw[1] ** 2 - 4 * raw[0] * raw[2] == D
        raw_norm_checks += 1
        pf = reduce_form(*raw)
        assert pf is not None and pf[1] ** 2 - 4 * pf[0] * pf[2] == D
        norm_checks += 1
        gens.append(pf)
        gens.append(inverse(pf))
    A = np.zeros((h, h), dtype=np.float64)
    for i, f in enumerate(forms):
        for g in gens:
            j = idx[compose_cohen(f, g, D)]
            A[i, j] += 1.0
    return forms, idx, gens, A, ls, norm_checks, raw_norm_checks


def check_group(forms, idx, D, rng, gens):
    ident = reduce_form(1, D % 2, ((D % 2) ** 2 - D) // 4)
    assert ident in idx
    identity_checks = 0
    inverse_checks = 0
    closure_pairs = 0
    for f in forms:
        assert compose_cohen(f, ident, D) == f
        assert compose_cohen(ident, f, D) == f
        identity_checks += 1
        inv = inverse(f)
        assert inv in idx
        assert compose_cohen(f, inv, D) == ident
        assert compose_cohen(inv, f, D) == ident
        inverse_checks += 1
        # Closure on every form against every reduced prime-norm generator.
        for g in gens:
            h = compose_cohen(f, g, D)
            assert h in idx
            closure_pairs += 1
    comm_checks = 0
    assoc_checks = 0
    random_closure = 0
    for _ in range(300):
        f = rng.choice(forms)
        g = rng.choice(forms)
        h = rng.choice(forms)
        fg = compose_cohen(f, g, D)
        gf = compose_cohen(g, f, D)
        assert fg == gf
        comm_checks += 1
        lhs = compose_cohen(fg, h, D)
        rhs = compose_cohen(f, compose_cohen(g, h, D), D)
        assert lhs == rhs
        assoc_checks += 1
        assert fg in idx
        random_closure += 1
    return {
        "identity": identity_checks,
        "inverse": inverse_checks,
        "closure_pairs": closure_pairs,
        "commutativity": comm_checks,
        "associativity": assoc_checks,
        "random_closure": random_closure,
    }


def is_bipartite_support(A):
    h = A.shape[0]
    if np.any(np.diag(A) > 0):
        return False
    color = [-1] * h
    for s in range(h):
        if color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            nbrs = np.nonzero(A[u] > 0)[0]
            for v in nbrs:
                v = int(v)
                if v == u:
                    return False
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    stack.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def analyze(A, deg, h):
    ev = np.sort(np.linalg.eigvalsh(A))[::-1] / float(deg)
    comps = int(np.sum(np.abs(ev - 1.0) < 1e-9))
    rho2 = float(np.max(np.abs(ev[1:]))) if h > 1 else 0.0
    spectral_bipartite = bool(comps == 1 and np.min(ev) <= -1.0 + 1e-9)
    P = A / float(deg)
    v = np.zeros(h, dtype=np.float64)
    v[0] = 1.0
    tmix = None
    for t in range(1, 2000):
        v = v @ P
        tv = 0.5 * np.abs(v - 1.0 / h).sum()
        if tv <= 0.05:
            tmix = t
            break
    return comps, rho2, tmix, float(ev[1]), float(ev[-1]), spectral_bipartite


def main():
    t0 = time.time()
    rng = random.Random(1)
    curves, tried = gen_curves(70701, 40)
    variants = ["k6_nonlazy", "k6_lazy", "k12_nonlazy", "k12_lazy"]
    per_variant = {name: [] for name in variants}
    checks = {
        "curves": 0,
        "identity_all_forms": 0,
        "inverse_all_forms": 0,
        "closure_all_forms_x_generators": 0,
        "random_commutativity_300_each": 0,
        "random_associativity_300_each": 0,
        "random_closure_300_each": 0,
        "reduced_generator_norm_equations": 0,
        "raw_prime_generator_norm_equations": 0,
    }
    base_k6 = None
    curve_summaries = []

    for c in curves:
        D = c["D"]
        forms, idx, gens6, A6, ls6, n6, rn6 = build_cayley(D, 6)
        forms12, idx12, gens12, A12, ls12, n12, rn12 = build_cayley(D, 12)
        assert forms == forms12 and idx == idx12
        gc = check_group(forms, idx, D, rng, gens12)
        checks["curves"] += 1
        checks["identity_all_forms"] += gc["identity"]
        checks["inverse_all_forms"] += gc["inverse"]
        checks["closure_all_forms_x_generators"] += gc["closure_pairs"]
        checks["random_commutativity_300_each"] += gc["commutativity"]
        checks["random_associativity_300_each"] += gc["associativity"]
        checks["random_closure_300_each"] += gc["random_closure"]
        checks["reduced_generator_norm_equations"] += n12
        checks["raw_prime_generator_norm_equations"] += rn12

        h = len(forms)
        I = np.eye(h, dtype=np.float64)
        matrices = {
            "k6_nonlazy": (A6, 12),
            "k6_lazy": (A6 + I, 13),
            "k12_nonlazy": (A12, 24),
            "k12_lazy": (A12 + I, 25),
        }
        curve_summaries.append({
            "p": c["p"], "a": c["a"], "b": c["b"], "r": c["r"],
            "t": c["t"], "D": D, "h": h,
            "primes6": ls6, "primes12": ls12,
        })
        for name in variants:
            A, deg = matrices[name]
            assert int(round(A.sum(axis=1)[0])) == deg
            comps, rho2, tmix, lam2, lam_min, spec_bip = analyze(A, deg, h)
            conn = bool(comps == 1)
            bipartite = bool(is_bipartite_support(A))
            bound = math.ceil(2.5 * math.log(h))
            ok = bool(conn and rho2 <= 0.72 and tmix is not None and tmix <= bound)
            per_variant[name].append({
                "p": c["p"], "D": D, "h": h, "deg": deg,
                "connected": conn, "components": comps,
                "bipartite": bipartite,
                "spectral_bipartite": spec_bip,
                "rho2": rho2, "lambda2": lam2, "lambda_min": lam_min,
                "tmix": tmix, "bound": bound, "pass": ok,
            })

    by_variant = {}
    for name in variants:
        rows = per_variant[name]
        rhos = [x["rho2"] for x in rows]
        tmix_vals = [x["tmix"] for x in rows if x["tmix"] is not None]
        deg = rows[0]["deg"]
        by_variant[name] = {
            "degree": deg,
            "connected": int(sum(x["connected"] for x in rows)),
            "bipartite": int(sum(x["bipartite"] for x in rows)),
            "spectral_bipartite": int(sum(x["spectral_bipartite"] for x in rows)),
            "pass_count": int(sum(x["pass"] for x in rows)),
            "median_rho2": round(float(np.median(rhos)), 4),
            "p90_rho2": round(float(np.percentile(rhos, 90)), 4),
            "max_rho2": round(float(np.max(rhos)), 4),
            "median_tmix_over_lnh": round(
                float(np.median([x["tmix"] / math.log(x["h"]) for x in rows if x["tmix"] is not None])), 3
            ) if tmix_vals else None,
            "ramanujan": round(2.0 * math.sqrt(deg - 1) / deg, 4),
        }

    base = by_variant["k6_nonlazy"]
    base_k6 = {
        "connected": base["connected"],
        "bipartite": base["bipartite"],
        "pass_count": base["pass_count"],
        "median_rho2": base["median_rho2"],
        "p90_rho2": base["p90_rho2"],
        "median_tmix_over_lnh": base["median_tmix_over_lnh"],
    }
    lk12 = by_variant["k12_lazy"]
    rho_gap = round(float(base["median_rho2"] - lk12["median_rho2"]), 4)
    cond_pass = lk12["pass_count"] >= 32
    cond_bip = lk12["bipartite"] == 0 and lk12["spectral_bipartite"] == 0
    cond_rho = rho_gap >= 0.05
    if cond_pass and cond_bip and cond_rho:
        verdict = "supports"
    elif lk12["pass_count"] <= 24:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "curves": len(curves),
        "tried_curves": tried,
        "no_sub_sqrt_claim": True,
        "h_range": [min(c["h"] for c in curves), max(c["h"] for c in curves)],
        "bits": sorted(set(c["p"].bit_length() for c in curves)),
        "by_variant": by_variant,
        "baseline_k6_nonlazy": base_k6,
        "lazy_k12_minus_nonlazy_k6_median_rho2_gap": rho_gap,
        "group_and_generator_checks": checks,
        "preregistered_conditions": {
            "lazy_k12_pass_count_ge_32": cond_pass,
            "lazy_k12_zero_bipartite": cond_bip,
            "median_rho2_gap_ge_0.05": cond_rho,
            "refute_if_lazy_k12_pass_count_le_24": lk12["pass_count"] <= 24,
        },
        "verdict": verdict,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
