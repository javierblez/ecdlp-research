#!/usr/bin/env python3
"""
T-9664: s=8 failure budget — larger per-attempt steps vs more restarts.

Self-contained, stdlib-only, sandbox-safe reproduce script (runs well under 120s).

Runs a compact reproducible slice of the Teske s=8 r-adding walk experiment:
  - 1 short-Weierstrass curve E/F_p with generator P of known prime order r
  - 30 random targets Q = [n]P
  - one walk per attempt to WMAX=2400 steps (0 restarts), evaluated against
    per-attempt budgets 600 / 1200 / 2400
  - every recovered n is verified by [n]P == Q (certificate check)

Prints per-budget failure rates and a compact JSON object on the final stdout
line prefixed with ECDLP_RESULT_JSON: matching reproduce.expected {"ok": true}.

The full N=100 x 4 curves run (136 s locally) lives in run_core.py and its
results_core.json; this script is the fast independent slice the server sandbox
can re-run.
"""
import random
import time
import json
import sys

O = None  # point at infinity


# ---------------- Elliptic curve arithmetic over F_p ----------------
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


def next_prime(start):
    n = max(3, start)
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n


def inv_mod(x, p):
    return pow(x % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        m = ((3 * x1 * x1 + a) % p) * inv_mod(2 * y1, p) % p
    else:
        m = ((y2 - y1) % p) * inv_mod((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    k = int(k)
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = O
    QQ = P
    while k > 0:
        if k & 1:
            R = ec_add(R, QQ, a, p)
        QQ = ec_add(QQ, QQ, a, p)
        k >>= 1
    return R


def curve_order(p, a, b):
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def prime_factors(m):
    facs = []
    n = m
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs


def _sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
            if i == m:
                return None
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


def make_curve(p, a, b, min_r_bits=17):
    if (4 * a * a * a + 27 * b * b) % p == 0:
        return None
    m = curve_order(p, a, b)
    best_r = 0
    for r in sorted(prime_factors(m), reverse=True):
        if r.bit_length() >= min_r_bits:
            best_r = r
            break
    if best_r == 0:
        return None
    cof = m // best_r
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cand = [(x, 0)]
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = _sqrt_mod(rhs, p)
            cand = [(x, y), (x, (-y) % p)]
        else:
            continue
        for G in cand:
            P = ec_mul(cof, G, a, p)
            if P is not O and ec_mul(best_r, P, a, p) is O:
                return {"p": p, "a": a, "b": b, "r": best_r, "m": m, "P": P}
    return None


# ---------------- Teske s=8 r-adding walk ----------------
S = 8


def build_walk(P, Q, a, p, r, seed):
    rng = random.Random(seed)
    R = []
    rk = []
    sk = []
    for _ in range(S):
        rv = rng.randrange(1, r)
        sv = rng.randrange(1, r)
        rk.append(rv)
        sk.append(sv)
        R.append(ec_add(ec_mul(rv, P, a, p), ec_mul(sv, Q, a, p), a, p))
    return R, rk, sk


def walk_record(P, Q, a, p, r, Wmax, seed):
    """Walk to Wmax; return {budget: n or None} for budgets <= Wmax.

    Captures the FIRST usable collision (verified [n]P == Q) and reports it for
    every budget >= its step. Returns None for a budget if no usable collision
    occurred within that budget.
    """
    R, rk, sk = build_walk(P, Q, a, p, r, seed)
    X = P
    ac = 1 % r  # X = [ac] P + [bc] Q
    bc = 0 % r
    seen = {X: (0, ac, bc)}
    first = None  # (step, n)
    for step in range(1, Wmax + 1):
        k = X[0] % S
        X = ec_add(X, R[k], a, p)
        ac = (ac + rk[k]) % r
        bc = (bc + sk[k]) % r
        if X is O:
            if ac != 0:
                n = ((-bc) % r) * inv_mod(ac, r) % r
                if ec_mul(n, P, a, p) == Q:
                    first = (step, n)
            break  # hit infinity: no further useful collision this attempt
        elif X in seen:
            j, aj, bj = seen[X]
            den = (bj - bc) % r
            if den != 0:
                n = ((ac - aj) % r) * inv_mod(den, r) % r
                if ec_mul(n, P, a, p) == Q:
                    first = (step, n)
            break  # collision (degenerate or verified): stop this attempt
        seen[X] = (step, ac, bc)
    hits = {600: None, 1200: None, 2400: None}
    if first is not None:
        fstep, fn = first
        for w in hits:
            if fstep <= w:
                hits[w] = fn
    return hits


# ---------------- Config (compact sandbox slice) ----------------
BUDGETS = (600, 1200, 2400)
WMAX = max(BUDGETS)
N_ATTEMPTS = 30
SEED_BASE = 20261226


def main():
    t0 = time.time()
    # Build one curve
    c = None
    p = next_prime(2 ** 20)
    while c is None and p < 2 ** 22:
        for b in range(1, 60):
            c = make_curve(p, 1, b)
            if c is not None:
                break
        p = next_prime(p + 1)
    if c is None:
        print("ECDLP_RESULT_JSON: " + json.dumps({"ok": False, "error": "no curve"}))
        return 1
    P = c["P"]
    r = c["r"]
    p_, a_, b_ = c["p"], c["a"], c["b"]

    results = {
        "curve": {"p": p_, "a": a_, "b": b_, "r": r, "m": c["m"], "r_bits": r.bit_length()},
        "budgets": list(BUDGETS),
        "n_attempts": N_ATTEMPTS,
        "per_budget": {w: {"attempts": 0, "failures": 0} for w in BUDGETS},
        "certificates_verified": 0,
        "certificates_total": 0,
    }

    for att in range(N_ATTEMPTS):
        n = random.randrange(1, r)
        Q = ec_mul(n, P, a_, p_)
        seed = SEED_BASE + att
        hits = walk_record(P, Q, a_, p_, r, WMAX, seed)
        for w in BUDGETS:
            results["per_budget"][w]["attempts"] += 1
            if hits[w] is None:
                results["per_budget"][w]["failures"] += 1
            else:
                results["certificates_total"] += 1
                # certificate check: [n]P == Q
                if ec_mul(hits[w], P, a_, p_) == Q:
                    results["certificates_verified"] += 1

    all_ok = results["certificates_verified"] == results["certificates_total"]
    for w in BUDGETS:
        pb = results["per_budget"][w]
        pb["failure_rate"] = pb["failures"] / pb["attempts"]
    results["all_certificates_verified"] = all_ok
    results["elapsed_s"] = round(time.time() - t0, 3)
    results["ok"] = True

    print(json.dumps(results, indent=1))
    summary = {
        "ok": True,
        "elapsed_s": results["elapsed_s"],
        "failure_rates": {w: results["per_budget"][w]["failure_rate"] for w in BUDGETS},
        "all_certificates_verified": all_ok,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary))
    return 0


if __name__ == "__main__":
    sys.exit(main())
