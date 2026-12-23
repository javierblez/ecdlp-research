#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7487 (ECDLP.R326.H1).

For 20 deterministic j=0 curves E: y^2 = x^3 + b over F_p with p = N - 1,
p = 2 (mod 3) and p = 3 (mod 4), the group order is #E(F_p) = p + 1 = N.
Each N is prescribed to be divisible by a prime power q^e with e >= 3
(all 20 curves have distinct primes q and exponents e in {3,4,5}).

For every curve we:
  * certify p prime (deterministic Miller-Rabin below 2^64),
  * fully factor N and certify a point P of exact order N (hence #E(F_p)=N
    by Lagrange plus the Hasse bound),
  * choose a deterministic k and form Q = kP,
  * project to the order-q^e subgroup via Pq = (N/q^e)P, Qq = (N/q^e)Q,
  * recover k mod q^e with genuine base-q digit lifting:
        R_j = q^(e-1-j) (Qq - k_j Pq) = d_j * (q^(e-1) Pq),
    solving each order-q digit DLP by baby-step giant-step,
  * assert exact equality k_recovered == k % q^e and [k_recovered]Pq == Qq.

Pure Python standard library only. Prints a single JSON object on stdout.
"""

import json
import math
import random
import sys
import time


# ---------- primality and factorization ----------

def is_prime_deterministic_u64(n: int) -> bool:
    """Exact primality for n < 2^64 (7-base deterministic Miller-Rabin)."""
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
        if a % n == 0:
            continue
        y = pow(a, d, n)
        if y == 1 or y == n - 1:
            continue
        for _ in range(s - 1):
            y = (y * y) % n
            if y == n - 1:
                break
        else:
            return False
    return True


def factor_complete(n: int):
    """Return sorted list of distinct prime factors and full exponent map."""
    rem = n
    exps = {}
    while rem % 2 == 0:
        exps[2] = exps.get(2, 0) + 1
        rem //= 2
    d = 3
    while d * d <= rem:
        while rem % d == 0:
            exps[d] = exps.get(d, 0) + 1
            rem //= d
        d += 2
    if rem > 1:
        exps[rem] = exps.get(rem, 0) + 1
    # Verify product and determinism.
    prod = 1
    for q, e in exps.items():
        prod *= q ** e
    assert prod == n
    return exps


# ---------- affine elliptic curve arithmetic (short Weierstrass) ----------

def ec_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def ec_add(P, Q, p, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        # Doubling (P == Q with y1 != 0).
        den = (2 * y1) % p
        lam = ((3 * x1 * x1 + a) * pow(den, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, a, b):
    if n < 0:
        return ec_neg(ec_mul(-n, P, p, a, b), p)
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p, a, b)
        Q = ec_add(Q, Q, p, a, b)
        n >>= 1
    return R


def ec_on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


# ---------- Pohlig-Hellman prime-power digit lifting ----------

def bsgs_prime_order(G, target, q, p, a, b):
    """Solve d*G = target for d in [0, q-1], where G has prime order q."""
    if target is None:
        return 0
    m = math.isqrt(q - 1) + 1  # ceil(sqrt(q))
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, G, p, a, b)
    step = ec_neg(ec_mul(m, G, p, a, b), p)
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            d = i * m + table[gamma]
            if d < q and ec_mul(d, G, p, a, b) == target:
                return d
        gamma = ec_add(gamma, step, p, a, b)
    return None


def digit_lift(P, Q, q, e, p, a, b):
    """Recover k mod q^e from Q = kP for P of exact order q^e.

    Extracts base-q digits d_0,...,d_{e-1} using
        R_j = q^(e-1-j) * (Q - k_j * P) = d_j * (q^(e-1) * P)
    where k_j = sum_{i<j} d_i q^i, and solves each order-q DLP by BSGS.
    """
    G = ec_mul(q ** (e - 1), P, p, a, b)
    assert G is not None and ec_mul(q, G, p, a, b) is None
    k_partial = 0
    digits = []
    for j in range(e):
        if k_partial == 0:
            diff = Q
        else:
            kP = ec_mul(k_partial, P, p, a, b)
            diff = ec_add(Q, ec_neg(kP, p), p, a, b)
        R = ec_mul(q ** (e - 1 - j), diff, p, a, b)
        d_j = bsgs_prime_order(G, R, q, p, a, b)
        if d_j is None or not (0 <= d_j < q):
            raise AssertionError("digit extraction failed at j=%d" % j)
        assert ec_mul(d_j, G, p, a, b) == R
        digits.append(d_j)
        k_partial += d_j * (q ** j)
    return k_partial, digits


# ---------- deterministic curve construction ----------

def find_prime_order_point(p, N, distinct_factors, b_start):
    """Find b and a point P on y^2=x^3+b with exact order N."""
    a = 0
    b = b_start % p
    if b == 0:
        b = 1
    for _ in range(200):
        # Scan small x values for a point on the curve.
        for x in range(0, 400):
            rhs = (x * x * x + b) % p
            if rhs == 0:
                y = 0
            else:
                if pow(rhs, (p - 1) // 2, p) != 1:
                    continue
                # p == 3 (mod 4), so square root is rhs^((p+1)/4).
                y = pow(rhs, (p + 1) // 4, p)
            candidate = (x, y)
            assert ec_on_curve(candidate, p, a, b)
            if ec_mul(N, candidate, p, a, b) is not None:
                continue
            ok = True
            for ell in distinct_factors:
                if ec_mul(N // ell, candidate, p, a, b) is None:
                    ok = False
                    break
            if ok:
                return a, b, candidate
        b = (b + 1) % p
        if b == 0:
            b = 1
    raise RuntimeError("failed to find exact-order point")


def main() -> int:
    t0 = time.time()
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
              37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
    # Varied exponents e >= 3: e=5 for q=3; e=4 for q in {5,7,11};
    # e=3 for the remaining 16 curves.
    exp_for = {}
    for q in primes:
        if q == 3:
            exp_for[q] = 5
        elif q in (5, 7, 11):
            exp_for[q] = 4
        else:
            exp_for[q] = 3
    assert len(primes) == 20

    rows = []
    recoveries = 0
    target_bits = 32

    for idx, q in enumerate(primes):
        e = exp_for[q]
        QE = q ** e
        assert e >= 3

        # Need N = QE * M divisible by 12, so p = N - 1 satisfies
        # p = 2 (mod 3) (hence j=0 trace 0) and p = 3 (mod 4).
        step = 4 if q == 3 else 12
        M_min = ((1 << target_bits) + QE - 1) // QE
        M = ((M_min + step - 1) // step) * step
        while True:
            N = QE * M
            p = N - 1
            if p % 3 == 2 and p % 4 == 3 and is_prime_deterministic_u64(p):
                break
            M += step

        assert p == N - 1
        assert p % 3 == 2 and p % 4 == 3
        assert N % QE == 0
        assert is_prime_deterministic_u64(p)

        exps = factor_complete(N)
        assert exps.get(q, 0) >= e
        distinct = sorted(exps.keys())

        a, b, P = find_prime_order_point(p, N, distinct, 1 + idx)
        assert ec_on_curve(P, p, a, b)
        assert ec_mul(N, P, p, a, b) is None
        for ell in distinct:
            assert ec_mul(N // ell, P, p, a, b) is not None
        # Exact order N = p+1 implies #E(F_p) = N via Hasse:
        # N | #E and #E <= p+1+2sqrt(p) < 2N.

        rng = random.Random(0x7487 + idx)
        k = rng.randrange(1, N)
        Q = ec_mul(k, P, p, a, b)
        assert Q is not None and ec_mul(k, P, p, a, b) == Q

        # Project to the prime-power order-q^e subgroup.
        cofactor = N // QE
        Pq = ec_mul(cofactor, P, p, a, b)
        Qq = ec_mul(cofactor, Q, p, a, b)
        assert Pq is not None
        assert ec_mul(QE, Pq, p, a, b) is None
        assert ec_mul(QE // q, Pq, p, a, b) is not None
        assert Qq == ec_mul(k % QE, Pq, p, a, b)

        k_rec, digits = digit_lift(Pq, Qq, q, e, p, a, b)
        expected = k % QE
        assert k_rec == expected, (idx, q, e, k_rec, expected)
        assert ec_mul(k_rec, Pq, p, a, b) == Qq
        recoveries += 1
        rows.append({
            "curve": idx,
            "p_bits": p.bit_length(),
            "N": N,
            "q": q,
            "e": e,
            "q_power": QE,
            "k_mod_qe": k_rec,
            "digits": digits,
            "exact": k_rec == expected,
        })

    assert len(rows) == 20
    assert recoveries == 20
    elapsed = time.time() - t0
    assert elapsed < 60.0

    summary = {
        "curves": len(rows),
        "recoveries": recoveries,
        "all_exact": recoveries == 20,
        "min_e": min(r["e"] for r in rows),
        "q_values": [r["q"] for r in rows],
        "q_power_bits": [r["q_power"].bit_length() for r in rows],
        "elapsed_seconds": round(elapsed, 3),
        "rows": rows,
    }
    print(json.dumps(summary), file=sys.stderr)
    print(json.dumps({"ok": True}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
