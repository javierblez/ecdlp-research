#!/usr/bin/env python3
"""
Deterministic pure-Python benchmark for ECDLP.R1116.H3 (T-10702).

Compares standard BSGS / Pollard-rho against negation-map (m = 2) quotient
search on certified prime-order curves over F_p with j notin {0, 1728}
(p = 10007, 40009, 100003), fixed RNG seed, measuring empirical speedup vs
sqrt(2) and fruitless 2-cycle frequency.

Pure stdlib only. Runtime well under 90s. Prints a compact JSON object on the
last stdout line with ``ok: true``.
"""
import json
import math
import random
import sys

SEED = 20261231  # fixed RNG seed

# Certified prime-order curves: (p, a, b, P=(x,y), r, j)
# r = #E(F_p) is prime, P has order r, j notin {0, 1728}.
CURVES = [
    (10007, 1, 28, (2, 5425), 9851, 4027),
    (40009, 1, 12, (0, 12023), 39901, 16900),
    (100003, 1, 5, (2, 86328), 99707, 71578),
]

NS = 20  # Pollard-rho runs per variant per curve


# ------------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p: y^2 = x^3 + a x + b.  None = infinity.
# ------------------------------------------------------------------------------

def inv(x, p):
    return pow(x % p, p - 2, p)


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def add(P, Q, a, p, counter=None):
    if counter is not None:
        counter[0] += 1
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, P, a, p, counter=None):
    R = None
    while k > 0:
        if k & 1:
            R = add(R, P, a, p, counter)
        P = add(P, P, a, p, counter)
        k >>= 1
    return R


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


def j_invariant(a, b, p):
    num = (4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert den != 0
    return (num * inv(den, p)) % p


# ------------------------------------------------------------------------------
# BSGS: standard (full group) vs negation-map quotient (x-coordinate).
# ------------------------------------------------------------------------------

def bsgs_standard(P, Q, a, p, r):
    """n = jm + i exact cover, m = ceil(sqrt r). Returns (ops, n, steps)."""
    m = math.isqrt(r - 1) + 1
    c = [0]
    table = {}
    R = None
    for i in range(m):
        table[R] = i
        R = add(R, P, a, p, c)
    mP = mul(m, P, a, p, c)
    cur = Q
    n = None
    for j in range(m):
        if cur in table:
            n = (j * m + table[cur]) % r
            break
        cur = add(cur, neg(mP, p), a, p, c)
    assert n is not None and mul(n, P, a, p) == Q
    steps = 2 * m
    return c[0], n, steps


def bsgs_quotient(P, Q, a, p, r):
    """Negation-map quotient BSGS.

    B = G = ceil(sqrt((r+1)/2)) babies/giants; match x(Q - [jB]P) = x([i]P)
    gives n = jB +/- i mod r; candidates {+/- (jB + i), +/- (jB - i)} are
    verified exactly.  Complete coverage: {jB - i : i < B, j <= G} covers the
    contiguous interval [-(B-1), GB] and its negation covers [-GB, B-1], so the
    union covers [-GB, GB+B) with 2*B*B + B >= r, hence every residue mod r.
    Returns (ops, n, steps).
    """
    B = math.isqrt((r - 1) // 2) + 1
    assert 2 * B * B + B >= r
    c = [0]
    table = {}
    R = None
    for i in range(B):
        key = None if R is None else R[0]
        if key not in table:
            table[key] = i
        R = add(R, P, a, p, c)
    BP = mul(B, P, a, p, c)
    negBP = neg(BP, p)
    cur = Q
    n = None
    for j in range(B):
        key = None if cur is None else cur[0]
        if key in table:
            i = table[key]
            for cand in ((j * B + i) % r, (j * B - i) % r,
                         (-(j * B + i)) % r, (-(j * B - i)) % r):
                if mul(cand, P, a, p) == Q:
                    n = cand
                    break
        if n is not None:
            break
        cur = add(cur, negBP, a, p, c)
    assert n is not None, "quotient BSGS coverage failed"
    steps = 2 * B
    return c[0], n, steps


# ------------------------------------------------------------------------------
# Pollard rho: standard (point equality) vs negation-map quotient (x equality).
# ------------------------------------------------------------------------------

def rho_walk(P, Q, a, p, r, quotient, rng, cap):
    """Memoryful Pollard-rho collision search.

    Per-run randomized 3-branch walk (Teske-style): branches add u*P, v*Q and
    u*P + v*Q with random u, v.  State = (R, ac, bc) with R = ac*P + bc*Q.
    First repeated key (point for standard, x-coordinate for quotient) yields
    the relation used to solve for n.  Returns (ops, iters, solved, fruitless).
    """
    u = rng.randrange(1, r)
    v = rng.randrange(1, r)
    up = mul(u, P, a, p)
    vq = mul(v, Q, a, p)
    upvq = add(up, vq, a, p)
    addends = [(u, 0, up), (0, v, vq), (u, v, upvq)]

    def step(state):
        R, ac, bc = state
        branch = ((R[0] if R is not None else 0) % 3)
        dac, dbc, S = addends[branch]
        return add(R, S, a, p), (ac + dac) % r, (bc + dbc) % r

    state = (None, 0, 0)
    seen = {}
    ops = 0
    for it in range(1, cap + 1):
        state = step(state)
        ops += 1
        R, ac, bc = state
        key = (None if R is None else R[0]) if quotient else R
        if key in seen:
            R0, a0, b0 = seen[key]
            for sigma in ([1, -1] if quotient else [1]):
                d1 = (ac - sigma * a0) % r
                d2 = (bc - sigma * b0) % r
                if d2 == 0:
                    continue
                cand = (-d1 * inv(d2, r)) % r
                if mul(cand, P, a, p) == Q:
                    return ops, it, cand, False
            return ops, it, None, True  # fruitless cycle
        seen[key] = (R, ac, bc)
    return ops, cap, None, False  # no collision within cap (should not happen)


def certify_curve(p, a, b, P, r, j):
    """Verify curve certification: nonsingular, prime order, P order r, j."""
    assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0, "singular"
    assert is_prime(r), "r not prime"
    assert on_curve(P, a, b, p) and P is not None, "P not on curve"
    assert mul(r, P, a, p) is None, "P order not dividing r"
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + (0 if rhs == 0 else (1 if pow(rhs, (p - 1) // 2, p) == 1 else -1))
    assert total == r, f"#E = {total} != {r}"
    assert j_invariant(a, b, p) == j % p
    assert j % p not in (0, 1728 % p), "special j-invariant"


def run_benchmark():
    results = {"curves": [], "ok": True}
    sqrt2 = math.sqrt(2)
    for (p, a, b, P, r, j) in CURVES:
        certify_curve(p, a, b, P, r, j)
        rng = random.Random(SEED)
        n = rng.randrange(1, r)
        Q = mul(n, P, a, p)
        assert mul(n, P, a, p) == Q  # correctness anchor Q = [n]P

        ops_std, n_std, steps_std = bsgs_standard(P, Q, a, p, r)
        assert n_std == n
        ops_quo, n_quo, steps_quo = bsgs_quotient(P, Q, a, p, r)
        assert n_quo == n
        bsgs_speedup = ops_std / ops_quo

        rho_stats = []
        cap = max(256, int(40 * math.sqrt(r)))
        for variant in ("standard", "quotient"):
            total_iters = 0
            total_ops = 0
            fruitless = 0
            runs = 0
            for _k in range(NS):
                seed = rng.randrange(0, 1 << 30)
                run_rng = random.Random(seed)
                ops, iters, solved, fruitless_flag = rho_walk(
                    P, Q, a, p, r, variant == "quotient", run_rng, cap)
                if solved is None:
                    fruitless += 1
                    continue
                assert solved == n or solved == (r - n) % r
                total_iters += iters
                total_ops += ops
                runs += 1
            assert runs > 0, f"all {NS} rho runs failed on p={p} ({variant})"
            rho_stats.append({
                "variant": variant,
                "runs": runs,
                "fruitless": fruitless,
                "fruitless_freq": fruitless / NS,
                "avg_iters": total_iters / runs,
                "avg_ops": total_ops / runs,
            })
        std_avg = next(s for s in rho_stats if s["variant"] == "standard")
        quo_avg = next(s for s in rho_stats if s["variant"] == "quotient")
        rho_speedup = std_avg["avg_ops"] / quo_avg["avg_ops"]

        results["curves"].append({
            "p": p, "a": a, "b": b, "P": list(P), "r": r, "j": j,
            "n": n,
            "bsgs": {
                "standard_ops": ops_std,
                "quotient_ops": ops_quo,
                "steps_standard": steps_std,
                "steps_quotient": steps_quo,
                "speedup": bsgs_speedup,
            },
            "rho": rho_stats,
            "rho_speedup": rho_speedup,
            "sqrt2": sqrt2,
        })
    return results


def main():
    res = run_benchmark()
    print("ECDLP.R1116.H3 Python quotient benchmark (fixed seed %d)" % SEED)
    print(f"{'p':>7} {'r':>7} {'j':>7} {'bsgs_sp':>8} {'rho_sp':>8} "
          f"{'rho/sqrt2':>9} {'rho_fc':>8}")
    for c in res["curves"]:
        fc = c["rho"][1]
        print(f"{c['p']:>7} {c['r']:>7} {c['j']:>7} "
              f"{c['bsgs']['speedup']:>8.3f} {c['rho_speedup']:>8.3f} "
              f"{c['rho_speedup'] / math.sqrt(2):>9.3f} "
              f"{fc['fruitless_freq']:>8.3f}")
        print(f"    bsgs ops std={c['bsgs']['standard_ops']} quo={c['bsgs']['quotient_ops']}")
        for s in c["rho"]:
            print(f"    rho {s['variant']:>9} runs={s['runs']} avg_iters={s['avg_iters']:8.1f} "
                  f"fruitless={s['fruitless']}/{s['runs']} freq={s['fruitless_freq']:.3f}")
    print(json.dumps({"ok": True, "results": res}, separators=(",", ":")))


if __name__ == "__main__":
    main()
