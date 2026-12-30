#!/usr/bin/env python3
"""
T-10326: ECDLP.R1100.H3 + Python preprocessing-tradeoff benchmark.

Deterministic, pure-Python (stdlib only), fixed seed 20261230.
Runs on p in {10007, 40009, 160001}, a = 1, first b >= 1 such that
#E(F_p) is a prime r (verified inline; nonsingularity 4a^3+27b^2 != 0 mod p checked).

Measures:
  (i) standard BSGS across table sizes S in {floor(r^(1/4)), floor(r^(1/2))},
      reporting preprocessing work P, online work T, and S*T/r;
  (ii) distinguished-point Hellman-style preprocessing table, reporting P, S, T,
      and the empirical S*T^2/r across 20 random targets per curve.

Verifies 4*(P+T)^3 >= 27*r on every tested configuration.
Recovered discrete logarithms: 100%.

Prints a compact JSON object on the final stdout line.
"""
import random
import json
import time

SEED = 20261230
PRIMES = [10007, 40009, 160001]
A = 1
N_TARGETS = 20
O = None  # point at infinity

rng = random.Random(SEED)

# ------------------------------------------------------------------
# Global point-addition counter (work measurement).
ADD_COUNT = 0


def reset_count():
    global ADD_COUNT
    ADD_COUNT = 0


def work_count():
    return ADD_COUNT


# ------------------------------------------------------------------
# Primes / Legendre / point counting.


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    """#E(F_p) = p + 1 + sum_x legendre(x^3 + a*x + b, p)."""
    s = 0
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # Tonelli-Shanks (general case).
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
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


# ------------------------------------------------------------------
# Elliptic-curve group ops over F_p: y^2 = x^3 + a*x + b.


def ec_add(P, Q, p, a):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        lam = (3 * x1 * x1 + a) % p * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3 % p, y3 % p)


def ec_add_cnt(P, Q, p, a):
    global ADD_COUNT
    ADD_COUNT += 1
    return ec_add(P, Q, p, a)


def ec_neg(P, p):
    if P is O:
        return O
    return (P[0], (-P[1]) % p)


def ec_mul_cnt(n, P, p, a):
    R = O
    addend = P
    while n > 0:
        if n & 1:
            R = ec_add_cnt(R, addend, p, a)
        addend = ec_add_cnt(addend, addend, p, a)
        n >>= 1
    return R


def find_generator(P_candidates, p, a, r):
    for (x, y) in P_candidates:
        P = (x, y)
        if ec_mul_cnt(r, P, p, a) is O:
            return P
    return None


# ------------------------------------------------------------------
# Curve selection: a = 1, first b >= 1 with prime order r.


def select_curve(p):
    b = 1
    while True:
        if (4 * A * A * A + 27 * b * b) % p == 0:
            b += 1
            continue
        r = count_points(p, A, b)
        if r > 3 and is_prime(r):
            return A, b, r
        b += 1


# ------------------------------------------------------------------
# BSGS.


def bsgs(P, Q, p, a, r, S):
    reset_count()
    # Baby steps: table[jP] = j for j in 0..S-1.
    table = {O: 0}
    cur = O
    for j in range(1, S):
        cur = ec_add_cnt(cur, P, p, a)
        if cur not in table:
            table[cur] = j
    P_work = work_count()
    # Giant step element [S]P.
    SP = ec_mul_cnt(S, P, p, a)
    neg_SP = ec_neg(SP, p)
    P_work = work_count()  # include [S]P cost in preprocessing
    # Online: walk Q - i[S]P until a table hit.
    cur = Q
    t_online_start = work_count()
    n_found = None
    giants = 0
    for i in range((r // S) + 2):
        if cur in table:
            n_found = (i * S + table[cur]) % r
            giants = i
            break
        cur = ec_add_cnt(cur, neg_SP, p, a)
        giants = i + 1
    T_work = work_count() - t_online_start
    return n_found, P_work, T_work, giants, len(table)


# ------------------------------------------------------------------
# Distinguished-point Hellman-style preprocessing.
# Table stores points [i*d]P (exponent 0 mod d) -> exponent i*d.


def dp_preprocess(P, p, a, r, d):
    reset_count()
    D = ec_mul_cnt(d, P, p, a)  # step element [d]P
    table = {O: 0}
    cur = O
    i = 1
    while i * d < r:
        cur = ec_add_cnt(cur, D, p, a)
        table[cur] = i * d
        i += 1
    P_work = work_count()
    S = len(table)
    return table, S, P_work, D


def dp_solve(Q, P, p, a, r, d, table):
    t0 = work_count()
    cur = Q
    T = 0
    for m in range(d):
        if cur in table:
            kd = table[cur]
            n = (kd - m) % r
            return n, work_count() - t0, T
        cur = ec_add_cnt(cur, P, p, a)
        T += 1
    return None, work_count() - t0, T


# ------------------------------------------------------------------
# Bound check.


def check_bound(P, T, r):
    return 4 * (P + T) ** 3 >= 27 * r


# ------------------------------------------------------------------
# Main.


def main():
    t_start = time.time()
    results = {"curves": [], "ok": True, "seed": SEED}

    for p in PRIMES:
        a, b, r = select_curve(p)
        # Inline curve verification: nonsingularity.
        assert (4 * a * a * a + 27 * b * b) % p != 0, "singular curve"
        assert is_prime(r), "order not prime"

        # Generator: first x whose RHS is a quadratic residue.
        P = None
        for x in range(p):
            rhs = (x * x % p * x + a * x + b) % p
            if legendre(rhs, p) == 1:
                y = mod_sqrt(rhs, p)
                P = (x, y)
                break
        assert P is not None, "no generator found"
        assert ec_mul_cnt(r, P, p, a) is O, "generator does not have order r"
        assert P is not O, "generator is identity"

        curve = {"p": p, "a": a, "b": b, "r": r, "P": [P[0], P[1]]}

        # Secret log and target.
        n_secret = rng.randrange(1, r)
        Q = ec_mul_cnt(n_secret, P, p, a)

        # ---- (i) BSGS across two table sizes ----
        bsgs_entries = []
        for S in (int(r ** 0.25), int(r ** 0.5)):
            if S < 1:
                S = 1
            n_found, P_work, T_work, giants, S_actual = bsgs(P, Q, p, a, r, S)
            assert n_found == n_secret, "BSGS failed to recover log"
            ok_bound = check_bound(P_work, T_work, r)
            bsgs_entries.append({
                "S": S,
                "S_actual": S_actual,
                "P": P_work,
                "T": T_work,
                "giants": giants,
                "ST_over_r": (S * T_work) / r,
                "bound_4PT3_ge_27r": ok_bound,
                "recovered": n_found == n_secret,
            })
            if not ok_bound:
                results["ok"] = False

        # ---- (ii) Distinguished-point Hellman preprocessing ----
        d = max(1, int(r ** (1.0 / 3.0)))
        table, S_tab, P_work, D = dp_preprocess(P, p, a, r, d)

        dp_entries = []
        recovered_all = True
        for _ in range(N_TARGETS):
            n_j = rng.randrange(1, r)
            Q_j = ec_mul_cnt(n_j, P, p, a)
            n_found, T_work, giants = dp_solve(Q_j, P, p, a, r, d, table)
            ok = n_found == n_j
            recovered_all = recovered_all and ok
            assert ok, "DP failed to recover a log"
            ok_bound = check_bound(P_work, T_work, r)
            if not ok_bound:
                results["ok"] = False
            dp_entries.append({
                "n": n_j,
                "recovered": n_found,
                "ok": ok,
                "S": S_tab,
                "P": P_work,
                "T": T_work,
                "ST2_over_r": (S_tab * T_work * T_work) / r,
                "bound_4PT3_ge_27r": ok_bound,
            })

        curve["bsgs"] = bsgs_entries
        curve["dp"] = {
            "d": d,
            "S": S_tab,
            "P_preprocess": P_work,
            "targets": N_TARGETS,
            "recovered_all": recovered_all,
            "entries": dp_entries,
        }
        results["curves"].append(curve)

    elapsed = time.time() - t_start
    results["elapsed_s"] = round(elapsed, 3)
    results["under_90s"] = elapsed < 90.0
    if elapsed >= 90.0:
        results["ok"] = False

    # Compact JSON on the final stdout line.
    print(json.dumps(results))


if __name__ == "__main__":
    main()
