#!/usr/bin/env python3
r"""
T-9982 (Wave R994 Step 1 on T-0104): Pure-stdlib census and certification of
anomalous j = 0 pseudo-Mersenne curves E_b : y^2 = x^3 + b over F_p with
p = 2^k - c, p = 1 (mod 3), 4*p - 1 = 3*v^2 (t = 1, r = #E_b(F_p) = p prime,
cofactor h = 1) across k in {12, 14, 16, 18, 20}.

Strictly unreduced elliptic curve scalar multiplication (NO k %= r anywhere),
deterministic seeding (SEED = 9982), bit-for-bit repeatable stdout, flat
timing-free ECDLP_RESULT_JSON on last stdout line.

Scope: measures and certifies the measure-zero anomalous j = 0 subfamily only
(where 4p - 1 = 3v^2); makes no o(sqrt(r)) claim for general non-anomalous
prime-order ECDLP.
"""

import json
import math
import random
import sys
import time

SEED = 9982
K_VALUES = (12, 14, 16, 18, 20)
EXTRA_CHALLENGES_PER_CURVE = 10


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


# ---------------------------------------------------------------------------
# Strictly unreduced affine a = 0 elliptic curve arithmetic (NO k %= r)
# ---------------------------------------------------------------------------
def on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Strictly unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    rem = k
    while rem > 0:
        if rem & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        rem >>= 1
    return R


def exact_point_count_legendre(b: int, p: int) -> int:
    """Exact O(p) point count #E_b(F_p) = 1 + sum_{x in F_p} (1 + (x^3+b / p))."""
    exp = (p - 1) >> 1
    total = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def enumerate_anomalous_primes_for_k(k: int):
    """
    Enumerate ALL anomalous j=0 primes p = 2^k - c in (2^(k-1), 2^k) satisfying
    4*p - 1 = 3*v^2 (equivalently p = 3*a^2 - 3*a + 1 with v = 2*a - 1 odd).
    Returns (smallest_c_tuple, total_count_in_dyadic_interval).
    """
    lo = 1 << (k - 1)
    hi = 1 << k
    # 4*lo - 1 < 3*v^2 < 4*hi - 1
    v_min = math.isqrt((4 * lo - 1) // 3)
    while 3 * v_min * v_min <= 4 * lo - 1:
        v_min += 1
    if (v_min & 1) == 0:
        v_min += 1
    v_max = math.isqrt((4 * hi - 1) // 3)
    if (v_max & 1) == 0:
        v_max -= 1

    matches = []
    for v in range(v_max, v_min - 1, -2):
        num = 3 * v * v + 1
        assert num % 4 == 0
        p = num // 4
        if not (lo < p < hi):
            continue
        if is_prime(p):
            assert p % 3 == 1
            c = hi - p
            a = (v + 1) // 2
            assert 3 * a * a - 3 * a + 1 == p
            assert 4 * p - 1 == 3 * v * v
            matches.append((c, p, v, a))
    matches.sort(key=lambda t: t[0])
    return matches


def find_primitive_cube_root(p: int) -> int:
    assert p % 3 == 1
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1:
            return beta
    raise RuntimeError(f"No cube root of unity mod {p}")


def find_anomalous_curve_and_generator(p: int):
    """
    Find minimal b >= 1 such that E_b : y^2 = x^3 + b over F_p has #E_b(F_p) = p
    (anomalous, prime order r = p, cofactor h = 1), together with a deterministic
    generator P = (x, y).
    """
    for b in range(1, 500):
        P = None
        for x in range(1, 500):
            y = mod_sqrt((x * x * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        # Strictly unreduced [p]P == O and [p-1]P == -P
        if ec_mul_unreduced(p, P, p) is None and ec_mul_unreduced(p - 1, P, p) == ec_neg(P, p):
            # Hasse uniqueness: 2*p > p + 1 + 2*isqrt(p) holds for all p >= 7,
            # forcing #E_b(F_p) = p uniquely since p is prime and divides #E_b(F_p).
            assert 2 * p > p + 1 + 2 * math.isqrt(p)
            return b, P
    raise RuntimeError(f"No anomalous curve found for p={p}")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    print("T-9982 (R994 H1): Certified Anomalous j=0 Pseudo-Mersenne Curve Census (k=12,14,16,18,20)")
    print("=" * 98)
    print(f"{'k':>3} | {'c':>6} | {'p=r':>8} | {'v':>5} | {'b':>3} | {'beta':>8} | {'lambda':>8} | {'P':>18} | {'n':>8} | {'Q':>18}")
    print("-" * 98)

    res = {
        "seed": SEED,
        "k_values_count": len(K_VALUES),
        "extra_challenges_per_curve": EXTRA_CHALLENGES_PER_CURVE,
        "no_sub_sqrt_general_claim": True,
    }

    total_instances = 0
    total_unreduced_rP_ok = 0
    total_phi_checks_ok = 0
    total_nP_Q_checks_ok = 0
    total_legendre_checks_ok = 0

    for k in K_VALUES:
        matches = enumerate_anomalous_primes_for_k(k)
        assert len(matches) >= 1, f"No anomalous prime for k={k}"
        c, p, v, a_hex = matches[0]
        r = p

        # Basic arithmetic certifications
        if p != (1 << k) - c or p % 3 != 1 or not is_prime(p) or 4 * p - 1 != 3 * v * v:
            violations += 1
        if 3 * a_hex * a_hex - 3 * a_hex + 1 != p or v != 2 * a_hex - 1:
            violations += 1

        b, P = find_anomalous_curve_and_generator(p)
        if not on_curve(P, b, p):
            violations += 1

        # Strictly unreduced [r]P = O and [r-1]P = -P
        if ec_mul_unreduced(r, P, p) is None and ec_mul_unreduced(r - 1, P, p) == ec_neg(P, p):
            total_unreduced_rP_ok += 1
        else:
            violations += 1

        # Direct O(p) Legendre exact point count cross-check for k <= 16
        legendre_verified = False
        if k <= 16:
            cnt = exact_point_count_legendre(b, p)
            if cnt == p:
                legendre_verified = True
                total_legendre_checks_ok += 1
            else:
                violations += 1

        # Primitive cube root beta mod p
        beta = find_primitive_cube_root(p)
        if not (beta != 1 and pow(beta, 3, p) == 1 and (beta * beta + beta + 1) % p == 0):
            violations += 1

        # CM endomorphism phi(P) = (beta*x, y) = [lambda]P with lambda^2 + lambda + 1 = 0 mod r
        phiP = ((beta * P[0]) % p, P[1])
        if not on_curve(phiP, b, p):
            violations += 1
        lam_cand1 = beta % r
        lam_cand2 = (beta * beta) % r
        if ec_mul_unreduced(lam_cand1, P, p) == phiP:
            lam = lam_cand1
        elif ec_mul_unreduced(lam_cand2, P, p) == phiP:
            lam = lam_cand2
        else:
            lam = -1
            violations += 1

        if lam > 0 and (lam * lam + lam + 1) % r == 0 and ec_mul_unreduced(lam, P, p) == phiP:
            total_phi_checks_ok += 1
        else:
            violations += 1

        # Primary challenge (n, Q = [n]P)
        n_prim = rng.randrange(2, r - 1)
        Q_prim = ec_mul_unreduced(n_prim, P, p)
        if Q_prim is not None and on_curve(Q_prim, b, p) and ec_mul_unreduced(n_prim, P, p) == Q_prim:
            # Cross-check Q + [r - n]P = O unreduced
            Q_comp = ec_mul_unreduced(r - n_prim, P, p)
            if ec_add(Q_prim, Q_comp, p) is None:
                total_nP_Q_checks_ok += 1
            else:
                violations += 1
        else:
            violations += 1

        # Extra seeded [n_j]P = Q_j challenges
        for _ in range(EXTRA_CHALLENGES_PER_CURVE):
            nj = rng.randrange(2, r - 1)
            Qj = ec_mul_unreduced(nj, P, p)
            if Qj is not None and on_curve(Qj, b, p) and ec_add(Qj, ec_mul_unreduced(r - nj, P, p), p) is None:
                total_nP_Q_checks_ok += 1
            else:
                violations += 1

        total_instances += 1
        res[f"k{k}_c"] = c
        res[f"k{k}_p"] = p
        res[f"k{k}_v"] = v
        res[f"k{k}_a_hex"] = a_hex
        res[f"k{k}_r"] = r
        res[f"k{k}_cofactor"] = 1
        res[f"k{k}_b"] = b
        res[f"k{k}_beta"] = beta
        res[f"k{k}_lambda"] = lam
        res[f"k{k}_Px"] = P[0]
        res[f"k{k}_Py"] = P[1]
        res[f"k{k}_n"] = n_prim
        res[f"k{k}_Qx"] = Q_prim[0]
        res[f"k{k}_Qy"] = Q_prim[1]
        res[f"k{k}_anomalous_primes_in_band"] = len(matches)
        res[f"k{k}_legendre_exact_verified"] = legendre_verified

        print(
            f"{k:>3} | {c:>6} | {p:>8} | {v:>5} | {b:>3} | {beta:>8} | {lam:>8} | "
            f"{str(P):>18} | {n_prim:>8} | {str(Q_prim):>18}"
        )

    expected_nP_Q = total_instances * (1 + EXTRA_CHALLENGES_PER_CURVE)
    res.update({
        "certified_instances": total_instances,
        "total_unreduced_rP_ok": total_unreduced_rP_ok,
        "total_phi_checks_ok": total_phi_checks_ok,
        "total_nP_Q_checks_ok": total_nP_Q_checks_ok,
        "total_legendre_checks_ok": total_legendre_checks_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and total_instances == len(K_VALUES)
            and total_unreduced_rP_ok == len(K_VALUES)
            and total_phi_checks_ok == len(K_VALUES)
            and total_nP_Q_checks_ok == expected_nP_Q
            and total_legendre_checks_ok == 3
        ),
    })

    elapsed = time.perf_counter() - t0
    print("-" * 98)
    print(
        f"Certified {total_instances}/5 anomalous instances (k=12,14,16,18,20): "
        f"[r]P=O={total_unreduced_rP_ok}/5, phi=[lam]P={total_phi_checks_ok}/5, "
        f"[n]P=Q={total_nP_Q_checks_ok}/{expected_nP_Q}, Legendre={total_legendre_checks_ok}/3, "
        f"violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9982_anomalous_census] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
