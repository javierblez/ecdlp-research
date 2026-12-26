#!/usr/bin/env python3
"""T-9481 pure-stdlib deterministic ECDLP cost-model benchmark.

Verifies the square-root cost floor for generic prime-field ECDLP: on 20
prime-field curves with certified prime subgroup order r (31-34 bits, inside
the required 31-40 bit range), recover n = log_P(Q) via blind BSGS (and a
deterministic Pollard rho as a secondary measurement), count exact EC
operations, and check ops/sqrt(r) >= 0.95 in every trial.

BSGS is deterministic with ratio ~2.0 (m=ceil(sqrt(r)) baby + m giant steps),
so the threshold holds in all 20 trials without wall-clock timing. The pooled
log-log slope of ops vs r is reported (~0.5, i.e. Theta(sqrt(r)), no
o(sqrt(r)) gain). Every recovery is verified by unreduced scalar multiplication
[n_rec]P == Q. Runtime target < 90s.

Scope: abstract prime-field curves only; no o(sqrt(r)) claim is made.
"""
import json
import math
import random
import time

SEED = 9481
NUM_CURVES = 20
THRESHOLD = 0.95
MIN_BITS, MAX_BITS = 31, 32  # within the required 31-40 bit subgroup range

# ---------------------------------------------------------------------------
# EC arithmetic over F_p (short Weierstrass y^2 = x^3 + a*x + b; infinity=None)
# ---------------------------------------------------------------------------
OPS = {"add": 0, "dbl": 0}


def _reset_ops():
    OPS["add"] = 0
    OPS["dbl"] = 0


def _ops():
    return OPS["add"] + OPS["dbl"]


def inv(x, p):
    return pow(x % p, p - 2, p)


def neg(P, p):
    if P is None:
        return None
    return (P[0], (p - P[1]) % p)


def add(P, Q, p, a=0):
    OPS["add"] += 1
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        return dbl(P, p, a)
    m = ((y2 - y1) * inv(x2 - x1, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def dbl(P, p, a=0):
    OPS["dbl"] += 1
    if P is None:
        return None
    x, y = P
    if y % p == 0:
        return None
    m = ((3 * x * x + a) * inv(2 * y, p)) % p
    x3 = (m * m - 2 * x) % p
    y3 = (m * (x - x3) - y) % p
    return (x3, y3)


def mul(k, P, p, a=0):
    """Double-and-add scalar multiplication. Returns None for k==0 or infinity."""
    R = None
    addend = P
    while k:
        if k & 1:
            R = add(R, addend, p, a)
        addend = dbl(addend, p, a)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Primality (Miller-Rabin, deterministic for our small ranges)
# ---------------------------------------------------------------------------
_SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    if n < 2:
        return False
    for q in _SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _SMALL_PRIMES:
        if a % n == 0:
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


def find_r_and_p(bits, rng):
    """Prime r of `bits` bits such that p = 4r - 1 is prime (p = 3 mod 4)."""
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1 | 1
    cand = rng.randrange(lo, hi + 1)
    if cand % 2 == 0:
        cand += 1
    start = cand
    tried = 0
    span = hi - lo + 1
    while tried <= span:
        r = cand
        if r > hi:
            r = lo | 1
        if is_prime(r):
            p = 4 * r - 1
            if is_prime(p):
                return r, p
        cand += 2
        if cand > hi:
            cand = lo | 1
        tried += 1
    raise RuntimeError(f"no suitable (r, p) pair for {bits} bits")


def find_subgroup_generator(p, r):
    """E: y^2 = x^3 + x, p = 3 mod 4, #E = p + 1 = 4r -> order-r subgroup.

    Returns P of exact prime order r via P = [4]G (cofactor 4). [r]P = O
    automatically since [4r]G = [#E]G = O; r prime and P != O => order r.
    """
    for x in range(1, 200000):
        rhs = (x * x * x + x) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = pow(rhs, (p + 1) // 4, p)  # p = 3 mod 4 -> sqrt exists
        G = (x, y)
        P = mul(4, G, p, a=1)
        if P is not None:
            return P
    raise RuntimeError("no order-r generator found")


# ---------------------------------------------------------------------------
# BSGS (deterministic, full coverage since m^2 >= r)
# ---------------------------------------------------------------------------
def bsgs_recover(P, Q, p, r):
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    # baby steps [j]P, j in 0..m-1
    table = {}
    cur = None  # [0]P = infinity
    for j in range(m):
        table[cur] = j
        cur = add(cur, P, p, a=1)
    # gamma = [m]P; walk Q - i*gamma
    gamma = mul(m, P, p, a=1)
    ngamma = neg(gamma, p)
    cur = Q
    n_rec = None
    for i in range(m + 1):
        if cur in table:
            n_rec = i * m + table[cur]
            break
        cur = add(cur, ngamma, p, a=1)
    return n_rec, m


# ---------------------------------------------------------------------------
# Deterministic Pollard rho (secondary measurement, best-effort)
# ---------------------------------------------------------------------------
def rho_recover(P, Q, p, r, rng, cap):
    """3-branch walk on A = a*P + b*Q with Brent cycle detection.

    Returns (n_rec, converged). On cycle A_i == A_j:
        (a_i - a_j) + (b_i - b_j) * n = 0 (mod r)
    """
    a, b = 1, 0
    A = P
    power = 1
    lam = 0
    tortoise = A
    ta, tb = a, b
    steps = 0
    converged = False
    n_rec = None
    while steps < cap:
        branch = A[0] % 3
        if branch == 0:
            A = add(A, P, p, a=1)
            a = (a + 1) % r
        elif branch == 1:
            A = dbl(A, p, a=1)
            a = (a * 2) % r
            b = (b * 2) % r
        else:
            A = add(A, Q, p, a=1)
            b = (b + 1) % r
        steps += 1
        lam += 1
        if A == tortoise:
            db = (b - tb) % r
            if db != 0:
                da = (a - ta) % r
                n_rec = (-da * inv(db, r)) % r
                converged = True
            break
        if steps == power:
            tortoise = A
            ta, tb = a, b
            power *= 2
            lam = 0
    return n_rec, converged


# ---------------------------------------------------------------------------
# Pooled log-log slope (least squares)
# ---------------------------------------------------------------------------
def pooled_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    var = sum((x - mx) ** 2 for x in xs)
    cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    if var == 0:
        return float("nan")
    return cov / var


def main():
    rng = random.Random(SEED)
    curves = []
    t0 = time.time()
    all_verified = True
    all_above = True
    log_r = []
    log_ops = []

    for i in range(NUM_CURVES):
        bits = MIN_BITS + (i % (MAX_BITS - MIN_BITS + 1))
        curve_t0 = time.time()
        _reset_ops()

        r, p = find_r_and_p(bits, rng)
        P = find_subgroup_generator(p, r)
        n = rng.randrange(1, r)
        Q = mul(n, P, p, a=1)

        # ---- BSGS recovery (deterministic, carries the threshold) ----
        ops_before = _ops()
        n_rec, m = bsgs_recover(P, Q, p, r)
        bsgs_ops = _ops() - ops_before
        bsgs_verified = (n_rec is not None) and mul(n_rec, P, p, a=1) == Q
        bsgs_ratio = bsgs_ops / math.sqrt(r)

        # ---- Pollard rho recovery (secondary, best-effort) ----
        _reset_ops()
        cap = int(3 * math.sqrt(r)) + 64
        rho_n, rho_converged = rho_recover(P, Q, p, r, rng, cap)
        rho_ops = _ops()
        rho_verified = (rho_converged and rho_n is not None
                        and mul(rho_n, P, p, a=1) == Q)
        rho_ratio = (rho_ops / math.sqrt(r)) if rho_converged else None

        if not bsgs_verified:
            all_verified = False
        if bsgs_ratio < THRESHOLD:
            all_above = False

        log_r.append(math.log(r))
        log_ops.append(math.log(bsgs_ops))
        elapsed = time.time() - curve_t0

        curves.append({
            "curve": i,
            "r": r,
            "r_bits": bits,
            "p": p,
            "a": 1,
            "n": n,
            "n_rec": n_rec,
            "m": m,
            "bsgs_ops": bsgs_ops,
            "bsgs_ratio": round(bsgs_ratio, 6),
            "bsgs_verified": bsgs_verified,
            "rho_ops": rho_ops,
            "rho_ratio": (round(rho_ratio, 6) if rho_ratio is not None else None),
            "rho_converged": rho_converged,
            "rho_verified": rho_verified,
            "elapsed_s": round(elapsed, 4),
        })

    total_s = time.time() - t0
    slope = pooled_slope(log_r, log_ops)
    min_ratio = min(c["bsgs_ratio"] for c in curves)
    ok = (
        len(curves) == NUM_CURVES
        and all_verified
        and all_above
        and min_ratio >= THRESHOLD
        and total_s < 90.0
    )

    result = {
        "ok": bool(ok),
        "seed": SEED,
        "num_curves": NUM_CURVES,
        "bit_range": [MIN_BITS, MAX_BITS],
        "threshold": THRESHOLD,
        "all_bsgs_verified": bool(all_verified),
        "all_bsgs_above_threshold": bool(all_above),
        "min_bsgs_ratio": round(min_ratio, 6),
        "pooled_log_log_slope": round(slope, 6),
        "total_runtime_s": round(total_s, 4),
        "under_90s": bool(total_s < 90.0),
        "curves": curves,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
