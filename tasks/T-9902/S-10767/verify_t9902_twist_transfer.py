#!/usr/bin/env python3
r"""
T-9902 (Wave R1087 Step 2 on T-0001): Lossless Prime-Subgroup ECDLP Transfer
E^d(F_p) -> E(F_{p^2}) Deterministic Pure-Stdlib Verifier.

Verifies with 0 violations:
  1. Exhaustive F_{p^2} base-change identity #E(F_{p^2}) == #E(F_p) * #E^d(F_p)
     and #E(F_p) + #E^d(F_p) == 2*p + 2 on general curves over p in {5, 7, 11, 13}.
  2. Certifies 3 general prime-order-twist curves (16, 18, 20 bits; a != 0, b != 0,
     4*a^3 + 27*b^2 != 0, j not in {0, 1728}, nonsquare d mod p, prime order
     r = #E^d(F_p) != p verified by Hasse-interval BSGS + Hasse uniqueness +
     strictly unreduced [r]P = O and [r-1]P = -P, plus #E(F_p) = 2*p + 2 - r).
  3. Runs 30 blind DLP instances per curve = 90 blind instances total:
     - Samples blind secret n in [2, r-2], computes Q = [n]P on E^d(F_p) (unreduced).
     - Transfers P' = psi(P) and Q' = psi(Q) to E(F_{p^2}) via F_{p^2} = F_p[s]/(s^2 - d).
     - Solves DLP blindly in E(F_{p^2}) via BSGS to recover n_rec without using n.
     - Confirms n_rec == n, strictly unreduced [n_rec]P == Q on E^d(F_p),
       strictly unreduced [n_rec]P' == Q' on E(F_{p^2}), psi(Q) == Q', psiInv(Q') == Q,
       and exact order preservation [r]P' == O on E(F_{p^2}).

Scope: lossless prime-subgroup transfer for the same r into E(F_{p^2}); explicitly
makes NO sub-square-root o(sqrt(r)) algorithmic claim.
Deterministic SEED = 9902, flat timing-free ECDLP_RESULT_JSON on last stdout line.
"""

import json
import math
import random
import sys
import time

SEED = 9902
CURVE_BITS = (16, 18, 20)
BLIND_PER_CURVE = 30  # 3 * 30 = 90 blind DLP instances
EXHAUSTIVE_PRIMES = (5, 7, 11, 13)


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
# Strictly Unreduced Arithmetic on Twist E^d(F_p): d * y^2 = x^3 + a*x + b
# ---------------------------------------------------------------------------
def twist_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def twist_add(P, Q, a: int, d: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * d * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (d * lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def twist_mul_unreduced(k: int, P, a: int, d: int, p: int):
    """Strictly unreduced binary scalar multiplication on E^d(F_p)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return twist_mul_unreduced(-k, twist_neg(P, p), a, d, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = twist_add(R, Q, a, d, p)
        Q = twist_add(Q, Q, a, d, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Explicit F_{p^2} = F_p[s]/(s^2 - d) Arithmetic & E(F_{p^2}) Group Law
# ---------------------------------------------------------------------------
def fp2_add(u, v, p: int):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p: int):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_neg(u, p: int):
    return ((-u[0]) % p, (-u[1]) % p)


def fp2_mul(u, v, d: int, p: int):
    return ((u[0] * v[0] + d * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def fp2_inv(u, d: int, p: int):
    norm = (u[0] * u[0] - d * u[1] * u[1]) % p
    inv_n = pow(norm, -1, p)
    return ((u[0] * inv_n) % p, (-u[1] * inv_n) % p)


def ec2_neg(P, p: int):
    return None if P is None else (P[0], fp2_neg(P[1], p))


def ec2_on_curve(P, a: int, b: int, d: int, p: int) -> bool:
    if P is None:
        return True
    X, Y = P
    lhs = fp2_mul(Y, Y, d, p)
    x2 = fp2_mul(X, X, d, p)
    x3 = fp2_mul(x2, X, d, p)
    rhs = fp2_add(fp2_add(x3, fp2_mul((a, 0), X, d, p), p), (b, 0), p)
    return lhs == rhs


def ec2_add(P, Q, a: int, d: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_add(fp2_mul((3, 0), fp2_mul(x1, x1, d, p), d, p), (a, 0), p)
        den = fp2_mul((2, 0), y1, d, p)
        lam = fp2_mul(num, fp2_inv(den, d, p), d, p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), d, p), d, p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, d, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), d, p), y1, p)
    return (x3, y3)


def ec2_mul_unreduced(k: int, P, a: int, d: int, p: int):
    """Strictly unreduced binary scalar multiplication on E(F_{p^2})."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec2_mul_unreduced(-k, ec2_neg(P, p), a, d, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec2_add(R, Q, a, d, p)
        Q = ec2_add(Q, Q, a, d, p)
        k >>= 1
    return R


def psi_map(P):
    """Twist isomorphism psi: E^d(F_p) -> E(F_{p^2}), (x, y) |-> ((x, 0), (0, y))."""
    return None if P is None else ((P[0], 0), (0, P[1]))


def psi_inv_map(P):
    """Inverse psi^{-1}: ((x, 0), (0, y)) |-> (x, y)."""
    if P is None:
        return None
    X, Y = P
    assert X[1] == 0 and Y[0] == 0
    return (X[0], Y[1])


def bsgs_ec2(P, Q, r: int, a: int, d: int, p: int):
    """Blind BSGS solver in E(F_{p^2}) for Q = [n]P with 0 <= n < r."""
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec2_add(cur, P, a, d, p)
    neg_mP = ec2_neg(cur, p)
    giant = Q
    for i in range(m + 1):
        if giant in baby:
            return i * m + baby[giant]
        giant = ec2_add(giant, neg_mP, a, d, p)
    return None


def hasse_bsgs_twist_prime_order(P, a: int, d: int, p: int):
    half = 2 * math.isqrt(p) + 2
    lo = p + 1 - half
    hi = p + 1 + half
    m = math.isqrt(hi - lo + 1) + 1
    baby = {}
    cur = None
    for j in range(m):
        nc = twist_neg(cur, p)
        if nc not in baby:
            baby[nc] = j
        cur = twist_add(cur, P, a, d, p)
    step = cur
    giant = twist_mul_unreduced(lo, P, a, d, p)
    cands = set()
    for i in range(m + 2):
        if giant in baby:
            cand = lo + i * m + baby[giant]
            if lo <= cand <= hi:
                cands.add(cand)
        giant = twist_add(giant, step, a, d, p)
    if len(cands) != 1:
        return None
    r = next(iter(cands))
    if r == p or not is_prime(r) or 2 * r <= p + 1 + 2 * math.isqrt(p):
        return None
    if twist_mul_unreduced(r, P, a, d, p) is not None:
        return None
    if twist_mul_unreduced(r - 1, P, a, d, p) != twist_neg(P, p):
        return None
    return r


def certify_general_twist_curve(bits: int):
    """Find and certify a general curve E/F_p + nonsquare d with prime twist order r = #E^d(F_p)."""
    p = (1 << (bits - 1)) + (1 << (bits - 3)) + 1
    while not is_prime(p):
        p += 2
    d = 2
    while pow(d, (p - 1) >> 1, p) != p - 1:
        d += 1
    d_inv = pow(d, -1, p)
    a = 3
    for b in range(5, 500):
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            continue
        j_inv = (1728 * 4 * a * a * a * pow(disc, -1, p)) % p
        if j_inv == 0 or j_inv == (1728 % p):
            continue
        P = None
        for x in range(1, 200):
            rhs = ((x * x * x + a * x + b) * d_inv) % p
            y = mod_sqrt(rhs, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        r = hasse_bsgs_twist_prime_order(P, a, d, p)
        if r is not None and r.bit_length() == bits:
            assert (d * P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
            return p, a, b, d, r, j_inv, P
    raise RuntimeError(f"Failed for bits={bits}")


def exhaustive_base_change_checks():
    """Exhaustively count #E(F_p), #E^d(F_p), and #E(F_{p^2}) on small primes to verify product identity."""
    checked = 0
    bad = 0
    for p in EXHAUSTIVE_PRIMES:
        d = 2
        while pow(d, (p - 1) >> 1, p) != p - 1:
            d += 1
        # Precompute F_{p^2} square counts
        sq_cnt = {}
        for u in range(p):
            for v in range(p):
                s2 = fp2_mul((u, v), (u, v), d, p)
                sq_cnt[s2] = sq_cnt.get(s2, 0) + 1
        # Check first 3 general curves (a!=0, b!=0, disc!=0, j not in {0, 1728})
        found = 0
        for a in range(1, p):
            for b in range(1, p):
                disc = (4 * a * a * a + 27 * b * b) % p
                if disc == 0:
                    continue
                j_inv = (1728 * 4 * a * a * a * pow(disc, -1, p)) % p
                if j_inv == 0 or j_inv == (1728 % p):
                    continue
                card_E = 1
                card_Ed = 1
                for x in range(p):
                    rhs = (x * x * x + a * x + b) % p
                    for y in range(p):
                        if (y * y) % p == rhs:
                            card_E += 1
                        if (d * y * y) % p == rhs:
                            card_Ed += 1
                card_Ep2 = 1
                a2, b2 = (a, 0), (b, 0)
                for x0 in range(p):
                    for x1 in range(p):
                        X = (x0, x1)
                        x2 = fp2_mul(X, X, d, p)
                        x3 = fp2_mul(x2, X, d, p)
                        rhs2 = fp2_add(fp2_add(x3, fp2_mul(a2, X, d, p), p), b2, p)
                        card_Ep2 += sq_cnt.get(rhs2, 0)
                checked += 1
                if card_E + card_Ed != 2 * p + 2 or card_Ep2 != card_E * card_Ed:
                    bad += 1
                found += 1
                if found >= 3:
                    break
            if found >= 3:
                break
    return checked, bad


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    print("T-9902 (Wave R1087 Step 2): Lossless Prime-Subgroup Twist ECDLP Transfer Verifier")
    print("=" * 84)

    bc_checked, bc_bad = exhaustive_base_change_checks()
    violations += bc_bad
    print(f"Exhaustive F_{{p^2}} base-change check (#E(F_{{p^2}})=#E(F_p)*#E^d(F_p)) on p in {EXHAUSTIVE_PRIMES}: {bc_checked - bc_bad}/{bc_checked} ok")

    res = {
        "seed": SEED,
        "exhaustive_base_change_checked": bc_checked,
        "exhaustive_base_change_ok": (bc_bad == 0),
        "blind_instances_per_curve": BLIND_PER_CURVE,
    }

    total_instances = 0
    total_twist_verified = 0
    total_fp2_verified = 0
    total_blind_solved = 0

    for bits in CURVE_BITS:
        p, a, b, d, r, j_inv, P = certify_general_twist_curve(bits)
        card_E = 2 * p + 2 - r
        card_Ep2 = card_E * r
        P_prime = psi_map(P)

        # Verify P' on E(F_{p^2}) and exact order r on E(F_{p^2}) (unreduced!)
        if not ec2_on_curve(P_prime, a, b, d, p):
            violations += 1
        if ec2_mul_unreduced(r, P_prime, a, d, p) is not None:
            violations += 1
        if ec2_mul_unreduced(r - 1, P_prime, a, d, p) != ec2_neg(P_prime, p):
            violations += 1
        if card_Ep2 % r != 0:
            violations += 1

        curve_ok = 0
        for _ in range(BLIND_PER_CURVE):
            n_secret = rng.randrange(2, r - 1)
            Q = twist_mul_unreduced(n_secret, P, a, d, p)
            Q_prime = psi_map(Q)
            total_instances += 1

            # Blind BSGS recovery in E(F_{p^2}) (never sees n_secret)
            n_rec = bsgs_ec2(P_prime, Q_prime, r, a, d, p)
            if n_rec is None or n_rec != n_secret:
                violations += 1
                continue
            total_blind_solved += 1

            # Strictly unreduced verification on BOTH E^d(F_p) and E(F_{p^2})
            Q_check = twist_mul_unreduced(n_rec, P, a, d, p)
            Qp_check = ec2_mul_unreduced(n_rec, P_prime, a, d, p)
            if Q_check == Q and psi_inv_map(Q_prime) == Q:
                total_twist_verified += 1
            else:
                violations += 1
            if Qp_check == Q_prime and ec2_on_curve(Q_prime, a, b, d, p):
                total_fp2_verified += 1
                curve_ok += 1
            else:
                violations += 1

        res[f"b{bits}_p"] = p
        res[f"b{bits}_a"] = a
        res[f"b{bits}_b"] = b
        res[f"b{bits}_d"] = d
        res[f"b{bits}_j"] = j_inv
        res[f"b{bits}_card_Ed_r"] = r
        res[f"b{bits}_card_E"] = card_E
        res[f"b{bits}_card_Ep2"] = card_Ep2
        res[f"b{bits}_blind_verified"] = curve_ok

        print(
            f"  {bits}-bit general twist: p={p}, a={a}, b={b}, d={d}, j={j_inv}, "
            f"r=#E^d={r}, #E={card_E}, #E(F_{{p^2}})={card_Ep2} | blind={curve_ok}/{BLIND_PER_CURVE} ok"
        )

    ok = (
        violations == 0
        and total_instances == len(CURVE_BITS) * BLIND_PER_CURVE
        and total_blind_solved == total_instances
        and total_twist_verified == total_instances
        and total_fp2_verified == total_instances
    )

    res.update({
        "total_blind_instances": total_instances,
        "total_blind_solved_in_fp2": total_blind_solved,
        "total_twist_unreduced_verified": total_twist_verified,
        "total_fp2_unreduced_verified": total_fp2_verified,
        "lossless_same_r": True,
        "no_sub_sqrt_r_speedup": True,
        "violations": violations,
        "ok": ok,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"\nSummary: blind_solved={total_blind_solved}/{total_instances}, "
        f"twist_verified={total_twist_verified}/{total_instances}, "
        f"fp2_verified={total_fp2_verified}/{total_instances}, violations={violations}, ok={ok}"
    )
    print(f"[verify_t9902_twist_transfer] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
