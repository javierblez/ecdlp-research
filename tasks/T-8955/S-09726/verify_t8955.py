#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8955:
Semaev f_3(x1, x2, X) discriminant Delta_X = 16(x1^3+7)(x2^3+7)
and twist-separation on y^2 = x^3 + 7.

Across the first 10 primes p = 7 (mod 12) with p >= 1009, tests 500
seeded random distinct pairs (x1,x2) per prime split across:
  (E,E): both x_i have x_i^3 + 7 a nonzero square mod p;
  (T,T): both have x_i^3 + 7 a non-square (quadratic twist points in
         the model -y^2 = x^3 + 7, equivalently y^2 = x^3 - 7 via
         X = -x for the x-coordinate);
  (E,T): one of each.
For every pair, verifies
    f3(x1,x2,X) = (x1-x2)^2 X^2 - 2(x1*x2*(x1+x2)+14) X
                  + (x1^2 x2^2 - 28(x1+x2))
has exact discriminant Delta_X = 16(x1^3+7)(x2^3+7) mod p.
For (E,E) pairs verifies the two F_p roots equal {x(P1+P2),x(P1-P2)}
on E7; for (T,T) pairs verifies the two roots equal the T-model
x-coordinates of the sum/difference (negated short E_{-7} X-coordinates);
for (E,T) pairs verifies f3 is irreducible (0 F_p roots).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic experiment only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8955
P_MIN = 1009
NUM_PRIMES = 10
PAIRS_PER_PRIME = 500


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return min(y, p - y)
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
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p):
    """Affine addition on short Weierstrass a = 0: E_b: y^2=x^3+b."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def f3_coeffs(x1, x2, p):
    A = (x1 - x2) ** 2 % p
    B = (-2 * (x1 * x2 * (x1 + x2) + 14)) % p
    C = (x1 * x1 * x2 * x2 - 28 * (x1 + x2)) % p
    return A, B, C


def f3_roots(x1, x2, p):
    A, B, C = f3_coeffs(x1, x2, p)
    disc = (B * B - 4 * A * C) % p
    if disc == 0:
        inv2a = pow((2 * A) % p, -1, p)
        return [(-B * inv2a) % p], disc
    if legendre(disc, p) != 1:
        return [], disc
    s = sqrt_mod(disc, p)
    inv2a = pow((2 * A) % p, -1, p)
    r1 = ((-B + s) * inv2a) % p
    r2 = ((-B - s) * inv2a) % p
    if r1 == r2:
        return [r1], disc
    return sorted([r1, r2]), disc


def lift_E(x, p):
    rhs = (pow(x, 3, p) + 7) % p
    y = sqrt_mod(rhs, p)
    if y is None:
        return None
    return (x, y)


def lift_T(x, p):
    """Twist model -y^2 = x^3 + 7, i.e. y^2 = -(x^3 + 7)."""
    rhs = (-(pow(x, 3, p) + 7)) % p
    y = sqrt_mod(rhs, p)
    if y is None:
        return None
    return (x, y)


def twist_x_sums(P1, P2, p):
    """Return x-coordinates in the T-model -y^2=x^3+7 of P1+P2 and P1-P2.

    Map T point (x,y) to short E_{-7}: X=-x, Y=y.  Sum there and return
    x_T = -X_sum.
    """
    x1, y1 = P1
    x2, y2 = P2
    Q1 = ((-x1) % p, y1)
    Q2 = ((-x2) % p, y2)
    S_plus = ec_add(Q1, Q2, p)
    S_minus = ec_add(Q1, ec_neg(Q2, p), p)
    if S_plus is None or S_minus is None:
        return None, None
    return (-S_plus[0]) % p, (-S_minus[0]) % p


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = []
    p = P_MIN
    while len(primes) < NUM_PRIMES:
        if p % 12 == 7 and is_prime(p):
            primes.append(p)
        p += 2
    if len(primes) != NUM_PRIMES or primes[0] != 1039:
        violations += 1

    total_pairs = 0
    total_disc_ok = 0
    total_ee_pairs = 0
    total_tt_pairs = 0
    total_et_pairs = 0
    total_ee_ok = 0
    total_tt_ok = 0
    total_et_ok = 0
    out = {
        "task": "T-8955",
        "seed": SEED,
        "primes_total": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "pairs_per_prime": PAIRS_PER_PRIME,
        "total_pairs": 0,
        "disc_identity_ok": 0,
        "ee_pairs_total": 0,
        "ee_root_match_ok": 0,
        "tt_pairs_total": 0,
        "tt_root_match_ok": 0,
        "et_pairs_total": 0,
        "et_zero_root_ok": 0,
        "all_disc_identity_ok": True,
        "all_ee_root_match_ok": True,
        "all_tt_root_match_ok": True,
        "all_et_zero_root_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | p | pairs | disc identity | E,E root match | "
        "T,T root match | E,T zero-root |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)

    for idx, prime in enumerate(primes):
        E_xs = [x for x in range(prime)
                if legendre(pow(x, 3, prime) + 7, prime) == 1]
        T_xs = [x for x in range(prime)
                if legendre(pow(x, 3, prime) + 7, prime) == -1]
        if not E_xs or not T_xs:
            violations += 1

        rng = random.Random(SEED * 1000 + prime)
        p_disc_ok = 0
        p_ee_ok = 0
        p_tt_ok = 0
        p_et_ok = 0
        p_ee_total = 0
        p_tt_total = 0
        p_et_total = 0

        for pair_idx in range(PAIRS_PER_PRIME):
            cls = pair_idx % 3  # 0: (E,E), 1: (T,T), 2: (E,T)
            if cls == 0:
                while True:
                    x1 = rng.choice(E_xs)
                    x2 = rng.choice(E_xs)
                    if x1 != x2:
                        break
                p_ee_total += 1
                total_ee_pairs += 1
                A, B, C = f3_coeffs(x1, x2, prime)
                disc = (B * B - 4 * A * C) % prime
                expected_disc = (16 * (pow(x1, 3, prime) + 7) *
                                 (pow(x2, 3, prime) + 7)) % prime
                disc_ok = (disc == expected_disc)
                roots, _ = f3_roots(x1, x2, prime)
                P1 = lift_E(x1, prime)
                P2 = lift_E(x2, prime)
                if P1 is None or P2 is None:
                    violations += 1
                    continue
                S_plus = ec_add(P1, P2, prime)
                S_minus = ec_add(P1, ec_neg(P2, prime), prime)
                if S_plus is None or S_minus is None:
                    violations += 1
                    continue
                expected_roots = sorted([S_plus[0], S_minus[0]])
                root_ok = (len(roots) == 2 and roots == expected_roots)
                if root_ok:
                    p_ee_ok += 1
                    total_ee_ok += 1
                else:
                    violations += 1
            elif cls == 1:
                while True:
                    x1 = rng.choice(T_xs)
                    x2 = rng.choice(T_xs)
                    if x1 != x2:
                        break
                p_tt_total += 1
                total_tt_pairs += 1
                A, B, C = f3_coeffs(x1, x2, prime)
                disc = (B * B - 4 * A * C) % prime
                expected_disc = (16 * (pow(x1, 3, prime) + 7) *
                                 (pow(x2, 3, prime) + 7)) % prime
                disc_ok = (disc == expected_disc)
                roots, _ = f3_roots(x1, x2, prime)
                P1 = lift_T(x1, prime)
                P2 = lift_T(x2, prime)
                if P1 is None or P2 is None:
                    violations += 1
                    continue
                xp, xm = twist_x_sums(P1, P2, prime)
                if xp is None or xm is None:
                    violations += 1
                    continue
                expected_roots = sorted([xp, xm])
                root_ok = (len(roots) == 2 and roots == expected_roots)
                if root_ok:
                    p_tt_ok += 1
                    total_tt_ok += 1
                else:
                    violations += 1
            else:
                x1 = rng.choice(E_xs)
                x2 = rng.choice(T_xs)
                if x1 == x2:
                    violations += 1
                    continue
                p_et_total += 1
                total_et_pairs += 1
                A, B, C = f3_coeffs(x1, x2, prime)
                disc = (B * B - 4 * A * C) % prime
                expected_disc = (16 * (pow(x1, 3, prime) + 7) *
                                 (pow(x2, 3, prime) + 7)) % prime
                disc_ok = (disc == expected_disc)
                roots, _ = f3_roots(x1, x2, prime)
                zero_ok = (len(roots) == 0 and legendre(disc, prime) == -1)
                if zero_ok:
                    p_et_ok += 1
                    total_et_ok += 1
                else:
                    violations += 1

            if disc_ok:
                p_disc_ok += 1
                total_disc_ok += 1
            else:
                violations += 1
            total_pairs += 1

        if p_disc_ok != PAIRS_PER_PRIME:
            out["all_disc_identity_ok"] = False
        if p_ee_ok != p_ee_total:
            out["all_ee_root_match_ok"] = False
        if p_tt_ok != p_tt_total:
            out["all_tt_root_match_ok"] = False
        if p_et_ok != p_et_total:
            out["all_et_zero_root_ok"] = False
        out.update({
            f"p{idx}": prime,
            f"p{idx}_disc_ok": p_disc_ok,
            f"p{idx}_ee_total": p_ee_total,
            f"p{idx}_ee_ok": p_ee_ok,
            f"p{idx}_tt_total": p_tt_total,
            f"p{idx}_tt_ok": p_tt_ok,
            f"p{idx}_et_total": p_et_total,
            f"p{idx}_et_ok": p_et_ok,
        })
        print(
            f"| {idx} | {prime} | {PAIRS_PER_PRIME} | {p_disc_ok}/500 | "
            f"{p_ee_ok}/{p_ee_total} | {p_tt_ok}/{p_tt_total} | "
            f"{p_et_ok}/{p_et_total} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and len(primes) == NUM_PRIMES
        and total_pairs == NUM_PRIMES * PAIRS_PER_PRIME
        and total_disc_ok == total_pairs
        and total_ee_ok == total_ee_pairs
        and total_tt_ok == total_tt_pairs
        and total_et_ok == total_et_pairs
        and out["all_disc_identity_ok"]
        and out["all_ee_root_match_ok"]
        and out["all_tt_root_match_ok"]
        and out["all_et_zero_root_ok"]
    )
    out.update({
        "total_pairs": total_pairs,
        "disc_identity_ok": total_disc_ok,
        "ee_pairs_total": total_ee_pairs,
        "ee_root_match_ok": total_ee_ok,
        "tt_pairs_total": total_tt_pairs,
        "tt_root_match_ok": total_tt_ok,
        "et_pairs_total": total_et_pairs,
        "et_zero_root_ok": total_et_ok,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8955 verification in {elapsed:.3f}s; "
        f"pairs={total_pairs}, disc={total_disc_ok}/{total_pairs}, "
        f"EE={total_ee_ok}/{total_ee_pairs}, TT={total_tt_ok}/{total_tt_pairs}, "
        f"ET_zero={total_et_ok}/{total_et_pairs}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
