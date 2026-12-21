#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2908 (Multi-Scalar.3):
Pippenger bucket MSM vs naive multi-scalar multiplication across 10 certified prime-order curves.
"""
import json
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_counted(k, P, p):
    R = None
    Q = P
    ops = 0
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
            ops += 1
        Q = ec_add(Q, Q, p)
        ops += 1
        k >>= 1
    return R, ops


def pippenger_msm(scalars, pts, p, c=4, max_bits=12):
    """Window-c Pippenger bucket MSM with exact group-op counter."""
    n_win = (max_bits + c - 1) // c
    W = 1 << c
    total = None
    ops = 0
    for w in range(n_win - 1, -1, -1):
        for _ in range(c):
            if total is not None:
                total = ec_add(total, total, p)
                ops += 1
        buckets = [None] * W
        shift = w * c
        mask = W - 1
        for s, P in zip(scalars, pts):
            d = (s >> shift) & mask
            if d > 0:
                buckets[d] = ec_add(buckets[d], P, p)
                ops += 1
        running = None
        win_sum = None
        for b_idx in range(W - 1, 0, -1):
            if buckets[b_idx] is not None:
                running = ec_add(running, buckets[b_idx], p)
                ops += 1
            if running is not None:
                win_sum = ec_add(win_sum, running, p)
                ops += 1
        if win_sum is not None:
            total = ec_add(total, win_sum, p)
            ops += 1
    return total, ops


def main():
    rng = random.Random(2908)
    curves = []
    p = 1009
    while len(curves) < 10:
        if p % 6 == 1 and is_prime(p):
            for b in range(2, 30):
                cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
                if is_prime(cnt) and cnt != p:
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                            curves.append((p, b, cnt, (x, y)))
                            break
                    break
        p += 6

    naive_ops_tot = 0
    pip_ops_tot = 0
    trials = 0
    for p, b, n, G in curves:
        pts = [ec_mul_counted(rng.randrange(1, n), G, p)[0] for _ in range(32)]
        for _ in range(5):
            scalars = [rng.randrange(1, n) for _ in range(32)]
            # Naive MSM
            acc = None
            n_ops = 0
            for s, P in zip(scalars, pts):
                mP, op = ec_mul_counted(s, P, p)
                acc = ec_add(acc, mP, p)
                n_ops += op + 1
            pip_res, p_ops = pippenger_msm(scalars, pts, p, c=4, max_bits=n.bit_length())
            assert acc == pip_res
            naive_ops_tot += n_ops
            pip_ops_tot += p_ops
            trials += 1

    print(json.dumps({
        "task": "T-2908",
        "curves_tested": len(curves),
        "msm_trials_n32": trials,
        "mean_naive_ops": round(naive_ops_tot / trials, 2),
        "mean_pippenger_ops": round(pip_ops_tot / trials, 2),
        "speedup_factor": round(naive_ops_tot / pip_ops_tot, 2),
        "all_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()
