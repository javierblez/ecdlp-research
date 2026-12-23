#!/usr/bin/env python3
"""T-7447 (Pollard-Rho-NegMap.1) pure-stdlib verifier.

This script implements a genuine 16-branch r-adding elliptic-curve Pollard
Rho solver with distinguished points on the prime-order curve

    E / F_p : y^2 = x^3 + 6,   p = 261127,   #E(F_p) = r = 261739 (prime),

and solves 30 deterministic random targets Q = [k]P, verifying 30/30 exact
recoveries [k']P = Q with 0 <= k' < r.

Walk details:
  * State R = a*P + b*Q is maintained with a, b in Z/rZ.
  * Sixteen fixed increments M_h = s_h*P + t_h*Q (h = 0..15) are built
    from sparse signed binary combinations of P and Q.
  * The branch selector h(R) is a deterministic function of the affine
    coordinates of R.
  * A point is distinguished when x(R) == 0 (mod 32), giving density 1/32.
  * Distinguished endpoints are stored in a dictionary mapping the point
    to its (a, b) pair.  A repeated distinguished point with b_i != b_j
    yields k = -(a_i - a_j) * (b_i - b_j)^(-1) mod r.
  * Local repeated points (fruitless cycles) are detected and discarded;
    a new independent walk start is sampled.

Cost accounting:
  * walk_ops counts the r-adding additions R <- R + M_{h(R)}, the core
    Pollard Rho work.
  * setup_ops counts point additions used to build the powers of two,
    the 16 branch increments, and the start points of the walks.
  * total_ops = walk_ops + setup_ops.
  Both empirical means are reported divided by sqrt(pi*r/2).
"""

import json
import math
import random
import time

P_CURVE = 261127
A_CURVE = 0
B_CURVE = 6
R_ORDER = 261739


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
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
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
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def point_count(p, a, b):
    """Exact group order of y^2 = x^3 + a*x + b over F_p via Legendre sums."""
    count = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            count += 1
        elif pow(rhs, exp, p) == 1:
            count += 2
    return count


def solve_target(target, P, p, a, r, seed, dp_bits=5):
    """Return (recovered_k, walk_ops, setup_ops, walks, fruitless_cycles)."""
    rng = random.Random(seed)
    setup_ops = 0  # point additions used in preprocessing and start points
    walk_ops = 0   # r-adding additions inside the walks

    # Precompute [2^i]P and [2^i]Q for i = 0..17 (r < 2^18).
    powP = [P]
    powQ = [target]
    for _ in range(1, 18):
        powP.append(ec_add(powP[-1], powP[-1], p, a))
        powQ.append(ec_add(powQ[-1], powQ[-1], p, a))
        setup_ops += 2

    def sparse_pair(nterms=6):
        nonlocal setup_ops
        exps = rng.sample(range(18), nterms)
        s = 0
        t = 0
        sP = None
        tQ = None
        for e in exps:
            sg = rng.choice((-1, 1))
            s += sg * (1 << e)
            sP = ec_add(sP, powP[e] if sg == 1 else ec_neg(powP[e], p), p, a)
            setup_ops += 1
            sg2 = rng.choice((-1, 1))
            t += sg2 * (1 << e)
            tQ = ec_add(tQ, powQ[e] if sg2 == 1 else ec_neg(powQ[e], p), p, a)
            setup_ops += 1
        M = ec_add(sP, tQ, p, a)
        setup_ops += 1
        return s % r, t % r, M

    # 16-branch r-adding walk increments M_h = s_h*P + t_h*Q.
    increments = []
    for _ in range(16):
        increments.append(sparse_pair())

    table = {}
    mask = (1 << dp_bits) - 1
    walks = 0
    fruitless = 0

    while True:
        ai, bi, R = sparse_pair(6)
        walks += 1
        local = set()
        reached_dp = False
        while True:
            if R is None:
                break
            if (R[0] & mask) == 0:
                reached_dp = True
                break
            if R in local:
                fruitless += 1
                break
            local.add(R)
            h = ((R[0] * 2654435761 + R[1] * 40503) >> 3) & 15
            s, t, M = increments[h]
            R = ec_add(R, M, p, a)
            walk_ops += 1
            ai = (ai + s) % r
            bi = (bi + t) % r
        if not reached_dp:
            continue
        if R in table:
            a0, b0 = table[R]
            if bi == b0:
                continue
            k = (-(ai - a0) * pow((bi - b0) % r, -1, r)) % r
            return k, walk_ops, setup_ops, walks, fruitless
        table[R] = (ai, bi)


def main():
    t0 = time.time()
    p = P_CURVE
    a = A_CURVE
    b = B_CURVE
    r = R_ORDER

    assert is_prime(p), "field prime certification failed"
    assert is_prime(r), "subgroup order prime certification failed"
    assert (4 * a * a * a + 27 * b * b) % p != 0, "singular curve"
    order = point_count(p, a, b)
    assert order == r, ("curve order mismatch", order, r)

    P = (1, 154262)
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(r, P, p, a) is None, "[r]P must be the identity"
    assert ec_mul(1, P, p, a) == P

    rng = random.Random(20261223)
    scalars = [rng.randrange(1, r) for _ in range(30)]

    solved = 0
    total_walk_ops = 0
    total_setup_ops = 0
    total_walks = 0
    total_fruitless = 0
    worst_walk_ops = 0
    checks = []

    for idx, k in enumerate(scalars):
        Q = ec_mul(k, P, p, a)
        assert Q is not None and ec_mul(r, Q, p, a) is None
        k_rec, wops, sops, walks, fruit = solve_target(
            Q, P, p, a, r, seed=1000 + 17 * idx, dp_bits=5)
        ok = ec_mul(k_rec, P, p, a) == Q and 0 <= k_rec < r
        assert ok, ("recovery failed", idx, k, k_rec)
        assert k_rec == k, ("discrete log mismatch", idx, k, k_rec)
        solved += 1
        total_walk_ops += wops
        total_setup_ops += sops
        total_walks += walks
        total_fruitless += fruit
        worst_walk_ops = max(worst_walk_ops, wops)
        checks.append({
            "target": idx,
            "recovered_k": k_rec,
            "exact_match": k_rec == k,
            "walk_ops": wops,
            "setup_ops": sops,
            "walks": walks,
            "fruitless_cycles": fruit,
        })

    n = len(scalars)
    mean_walk_ops = total_walk_ops / n
    mean_setup_ops = total_setup_ops / n
    mean_total_ops = (total_walk_ops + total_setup_ops) / n
    reference = math.sqrt(math.pi * r / 2.0)
    elapsed = time.time() - t0

    result = {
        "ok": True,
        "solved": solved,
        "total_targets": n,
        "curve": {"p": p, "a": a, "b": b, "r": r, "P": list(P)},
        "branch_count": 16,
        "distinguished_point_bits": 5,
        "order_certified": order == r,
        "r_prime_certified": is_prime(r),
        "exact_recoveries": solved == n,
        "reference_sqrt_pi_r_over_2": reference,
        "mean_walk_ops": mean_walk_ops,
        "ratio_walk_ops": mean_walk_ops / reference,
        "mean_setup_ops": mean_setup_ops,
        "mean_total_group_ops": mean_total_ops,
        "ratio_total_group_ops": mean_total_ops / reference,
        "mean_walks": total_walks / n,
        "mean_fruitless_cycles": total_fruitless / n,
        "worst_walk_ops": worst_walk_ops,
        "elapsed_seconds": elapsed,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
