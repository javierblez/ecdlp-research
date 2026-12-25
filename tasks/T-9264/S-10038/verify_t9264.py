#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9264 (ECDLP.R420J0.H3):
quadratic-twist pair sum, order-square sum, and secp256k1 6-twist profile.

For secp256k1 p = 2^256 - 2^32 - 977 and E: y^2 = x^3 + 7:
  - runs Cornacchia for 4p=t^2+3y^2, recovers (a,b) with p=a^2-ab+b^2
    and the six CM twist orders N_k = p+1 - s_k;
  - verifies the exact identities
      N0*N3 + N1*N4 + N2*N5 = 3(p^2+1),
      sum N_k^2 = 6(p^2+4p+1);
  - constructs the six twists E_k: y^2 = x^3 + 7*xi^k (primitive 6th
    root xi), matches each twist to its exact CM order by deterministic
    point annihilation, and verifies [N_k]P=O on 5 points per twist;
  - verifies the complete prime factorizations of all six twist orders
    and reports the largest prime factor of each of the 5 non-canonical
    twists (canonical twist order is the prime secp256k1 group order n).

Large-prime factors are checked by trial division/32-base Miller-Rabin
probable-prime tests.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9264
P = (1 << 256) - (1 << 32) - 977
CANON_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B_CURVE = 7
MR_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
)

# Complete prime factorizations of the six candidate secp twist orders
# indexed by s=(t0,t1,t2,-t0,-t1,-t2) from Cornacchia (a,b).
FACTORS_BY_INDEX = [
    [109903, 12977017, 383229727,
     211853322379233867315890044223858703031485253961775684523],
    [2, 2, 3, 20412485227, 83380711482738671590122559,
     5669387787833452836421905244327672652059],
    [115792089237316195423570985008687907852837564279074904382605163141518161494337],
    [3, 199, 18979, 5128356331187950431517,
     1992751017769525324118900703535975744264170999967],
    [2, 2, 7, 7, 10903, 10833080827, 5290657, 22921299619447,
     41245443549316649091297836755593555342121],
    [3, 3, 13, 13, 3319, 22639,
     1013176677300131846900870239606035638738100997248092069256697437031],
]


def is_probable_prime(n):
    if n < 2:
        return False
    for q in MR_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        rr = pow(a, (p + 1) // 4, p)
        return rr if rr * rr % p == a else None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r if r * r % p == a else None


def cornacchia_4p(p):
    rp = sqrt_mod(-3 % p, p)
    if rp is None:
        return None
    n = 4 * p
    r = 1 + 4 * (((rp - 1) * pow(4, -1, p)) % p)
    a0, a1 = n, r
    while a1 * a1 >= n:
        a0, a1 = a1, a0 % a1
    x = a1
    rem = n - x * x
    if rem < 0 or rem % 3 != 0:
        return None
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y != y2:
        return None
    return x, y


def primitive_sixth_root(p):
    g = 2
    while g < 10000:
        xi = pow(g, (p - 1) // 6, p)
        if (xi != 1 and pow(xi, 2, p) != 1 and
                pow(xi, 3, p) == p - 1 and pow(xi, 6, p) == 1):
            return xi
        g += 1
    return None


def ec_add(Pt, Qt, p, b):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 % p) * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, Pt, p, b):
    if k < 0:
        if Pt is None:
            return None
        Pt = (Pt[0], (-Pt[1]) % p)
        k = -k
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        k >>= 1
    return R


def point_on_twist(p, b, rng):
    while True:
        x = rng.randrange(0, p)
        rhs = (pow(x, 3, p) + b) % p
        y = sqrt_mod(rhs, p)
        if y is None or y == 0:
            continue
        return (x, y)


def main():
    t0 = time.perf_counter()
    p = P
    violations = 0
    prime_ok = is_probable_prime(p)
    if not prime_ok:
        violations += 1
    c = cornacchia_4p(p)
    if c is None:
        raise RuntimeError("Cornacchia failed")
    x, y = c
    if (x + y) % 2 != 0:
        y = -y
    a = (x + y) // 2
    b = y
    norm_ok = (a * a - a * b + b * b == p and x * x + 3 * y * y == 4 * p)
    if not norm_ok:
        violations += 1
    t0v = 2 * a - b
    t1v = a + b
    t2v = -a + 2 * b
    traces = [t0v, t1v, t2v, -t0v, -t1v, -t2v]
    orders = [p + 1 - s for s in traces]
    pair_sum_ok = (orders[0] * orders[3] + orders[1] * orders[4] +
                   orders[2] * orders[5] == 3 * (p * p + 1))
    sq_sum_ok = (sum(o * o for o in orders) ==
                 6 * (p * p + 4 * p + 1))
    if not (pair_sum_ok and sq_sum_ok):
        violations += 1

    # Match six actual twists E_k: y^2=x^3+7*xi^k to candidate orders.
    xi = primitive_sixth_root(p)
    if xi is None:
        violations += 1
    rng = random.Random(SEED)
    assigned = []
    twist_points_ok = 0
    for k in range(6):
        coeff = (B_CURVE * pow(xi, k, p)) % p
        pts = [point_on_twist(p, coeff, rng) for _ in range(3)]
        matches = [M for M in orders
                   if all(ec_mul(M, Pt, p, coeff) is None for Pt in pts)]
        if len(matches) != 1:
            violations += 1
            continue
        Nk = matches[0]
        extra = [point_on_twist(p, coeff, rng) for _ in range(2)]
        if all(ec_mul(Nk, Pt, p, coeff) is None for Pt in extra):
            assigned.append((k, Nk))
            twist_points_ok += 1
        else:
            violations += 1
    twist_match_ok = (len(assigned) == 6 and
                      set(N for _, N in assigned) == set(orders))
    if not twist_match_ok:
        violations += 1

    # Verify exact prime factorizations of all six twist orders.
    factors_ok = 0
    largest_noncanon = []
    canonical_twist_k = -1
    for idx, order in enumerate(orders):
        fs = FACTORS_BY_INDEX[idx]
        prod = 1
        for q in fs:
            prod *= q
        if prod == order and all(is_probable_prime(q) for q in set(fs)):
            factors_ok += 1
        else:
            violations += 1
    if CANON_N not in orders:
        violations += 1
    for k, Nk in sorted(assigned, key=lambda t: t[0]):
        if Nk == CANON_N:
            canonical_twist_k = k
        else:
            idx = orders.index(Nk)
            fs = FACTORS_BY_INDEX[idx]
            largest_noncanon.append((k, Nk, max(fs)))
    noncanon_ok = (len(largest_noncanon) == 5 and
                   canonical_twist_k >= 0 and
                   all(Nk != CANON_N for _, Nk, _ in largest_noncanon))
    if not noncanon_ok:
        violations += 1
    factor_all_ok = (factors_ok == 6)

    all_ok = (
        violations == 0
        and prime_ok and norm_ok
        and pair_sum_ok and sq_sum_ok
        and twist_points_ok == 6
        and twist_match_ok
        and factor_all_ok
        and noncanon_ok
    )
    out = {
        "task_id": "T-9264",
        "seed": SEED,
        "secp_p_hex": hex(p),
        "secp_p_bits": p.bit_length(),
        "p_probable_prime_ok": prime_ok,
        "cornacchia_norm_ok": norm_ok,
        "a_hex": hex(a),
        "b_hex": hex(b),
        "pair_sum_3p2_plus_1_ok": pair_sum_ok,
        "order_sq_sum_6p2_plus_4p_plus_1_ok": sq_sum_ok,
        "twists_verified_points_ok": twist_points_ok,
        "twists_match_candidate_orders_ok": twist_match_ok,
        "canonical_twist_index": canonical_twist_k,
        "six_factorizations_ok": factor_all_ok,
        "five_noncanonical_ok": noncanon_ok,
        "factorization_method": "embedded_exact_factorizations_32base_MR_probable",
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    for i, (k, Nk, lpf) in enumerate(largest_noncanon):
        out[f"noncanon{i}_twist_index"] = k
        out[f"noncanon{i}_order_hex"] = hex(Nk)
        out[f"noncanon{i}_largest_prime"] = str(lpf)
        out[f"noncanon{i}_largest_bits"] = lpf.bit_length()
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9264 in {elapsed:.3f}s; p_bits={p.bit_length()}, "
        f"pair_sum={pair_sum_ok}, sq_sum={sq_sum_ok}, "
        f"twists={twist_points_ok}/6, factors={factors_ok}/6, "
        f"canonical_k={canonical_twist_k}, "
        f"noncanon_lpf_bits={[lp.bit_length() for _,_,lp in largest_noncanon]}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
