#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9262 (ECDLP.R420J0.H1):
Eisenstein unit-orbit trace power-sums and 6-twist Cornacchia verification.

For p = 1000003 and secp256k1 p = 2^256 - 2^32 - 977:
  - runs Cornacchia's algorithm for 4p = t^2 + 3y^2, recovers (a,b) with
    p = a^2 - ab + b^2, t0=2a-b, t1=a+b, t2=-a+2b;
  - verifies t0+t2=t1, t0^2+t1^2+t2^2=6p, t0^4+t1^4+t2^4=18p^2 and
    4p-t_i^2 identities;
  - constructs a primitive 6th root xi mod p, the six twists
    E_k: y^2 = x^3 + xi^k, matches each twist to its exact order among
    the six algebraic orders N_k = p+1 - s_k with
    s=(t0,t1,t2,-t0,-t1,-t2), and verifies [N_k]P_k = O on multiple
    deterministic points on every twist.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9262
P_SMALL = 1000003
P_SECP = (1 << 256) - (1 << 32) - 977
MR_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
)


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
        r = pow(a, (p + 1) // 4, p)
        return r if r * r % p == a else None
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
    n = 4 * p
    rp = sqrt_mod(-3 % p, p)
    if rp is None:
        return None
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


def ec_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 % p) * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, b):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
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


def verify_prime_case(p, label, rng, violations):
    p_prime = is_probable_prime(p)
    # p=1000003 and the 256-bit secp prime are checked via 32-base MR;
    # we also check p mod 3 == 1 and p mod 4 == 3.
    p_mod3 = p % 3
    p_mod4 = p % 4
    if p_mod3 != 1 or p_mod4 != 3:
        violations[0] += 1
    c = cornacchia_4p(p)
    if c is None:
        violations[0] += 1
        return None
    x, y = c
    t0 = x
    b_cand = y
    # choose signs so a=(t0+b)/2 is integral; x,y both odd for p=3 mod 4.
    if (t0 + b_cand) % 2 != 0:
        b_cand = -b_cand
    a = (t0 + b_cand) // 2
    b = b_cand
    norm_ok = (a * a - a * b + b * b == p and
               x * x + 3 * y * y == 4 * p)
    tt0 = 2 * a - b
    tt1 = a + b
    tt2 = -a + 2 * b
    trace_identities_ok = (
        tt0 + tt2 == tt1 and
        tt0 * tt0 + tt1 * tt1 + tt2 * tt2 == 6 * p and
        tt0 ** 4 + tt1 ** 4 + tt2 ** 4 == 18 * p * p and
        4 * p - tt0 * tt0 == 3 * b * b and
        4 * p - tt1 * tt1 == 3 * (a - b) ** 2 and
        4 * p - tt2 * tt2 == 3 * a * a
    )
    if not (norm_ok and trace_identities_ok):
        violations[0] += 1
    candidates = [
        p + 1 - tt0, p + 1 - tt1, p + 1 - tt2,
        p + 1 + tt0, p + 1 + tt1, p + 1 + tt2,
    ]
    xi = primitive_sixth_root(p)
    if xi is None:
        violations[0] += 1
        return None
    assigned = []
    twist_order_ok = 0
    points_tested = 0
    for k in range(6):
        coeff = pow(xi, k, p)
        # Find a candidate order annihilating deterministic twist points.
        pts = [point_on_twist(p, coeff, rng) for _ in range(3)]
        matches = []
        for M in candidates:
            if all(ec_mul(M, Pt, p, coeff) is None for Pt in pts):
                matches.append(M)
        if len(matches) != 1:
            violations[0] += 1
            continue
        Nk = matches[0]
        # Verify on additional points as well.
        extra_pts = [point_on_twist(p, coeff, rng) for _ in range(2)]
        if all(ec_mul(Nk, Pt, p, coeff) is None for Pt in extra_pts):
            twist_order_ok += 1
            assigned.append(Nk)
            points_tested += 5
        else:
            violations[0] += 1
    set_ok = (len(assigned) == 6 and set(assigned) == set(candidates))
    if not set_ok:
        violations[0] += 1
    return {
        "label": label,
        "p": p,
        "p_bits": p.bit_length(),
        "p_mod3": p_mod3,
        "p_mod4": p_mod4,
        "p_prime_ok": p_prime,
        "cornacchia_ok": norm_ok,
        "a": a,
        "b": b,
        "t0": tt0,
        "t1": tt1,
        "t2": tt2,
        "trace_identities_ok": trace_identities_ok,
        "xi": xi,
        "twist_order_ok": twist_order_ok,
        "assigned_orders": assigned,
        "candidate_set_match_ok": set_ok,
        "points_tested": points_tested,
    }


def main():
    t0 = time.perf_counter()
    violations = [0]
    rng = random.Random(SEED)
    r1 = verify_prime_case(P_SMALL, "p1000003", rng, violations)
    r2 = verify_prime_case(P_SECP, "secp_p", rng, violations)

    small_ok = (r1 is not None and r1["cornacchia_ok"] and
                r1["trace_identities_ok"] and r1["twist_order_ok"] == 6 and
                r1["candidate_set_match_ok"])
    secp_ok = (r2 is not None and r2["cornacchia_ok"] and
               r2["trace_identities_ok"] and r2["twist_order_ok"] == 6 and
               r2["candidate_set_match_ok"])
    all_ok = violations[0] == 0 and small_ok and secp_ok
    out = {
        "task_id": "T-9262",
        "seed": SEED,
        "p_small": P_SMALL,
        "p_small_a": r1["a"] if r1 else 0,
        "p_small_b": r1["b"] if r1 else 0,
        "p_small_t0": r1["t0"] if r1 else 0,
        "p_small_t1": r1["t1"] if r1 else 0,
        "p_small_t2": r1["t2"] if r1 else 0,
        "p_small_xi": r1["xi"] if r1 else 0,
        "p_small_prime_ok": r1["p_prime_ok"] if r1 else False,
        "p_small_twists_ok": r1["twist_order_ok"] if r1 else 0,
        "p_small_orders": ",".join(str(v) for v in r1["assigned_orders"]) if r1 else "",
        "small_case_ok": small_ok,
        "secp_p": str(P_SECP),
        "secp_p_bits": P_SECP.bit_length(),
        "secp_p_probable_prime_ok": r2["p_prime_ok"] if r2 else False,
        "secp_a": str(r2["a"]) if r2 else "",
        "secp_b": str(r2["b"]) if r2 else "",
        "secp_t0": str(r2["t0"]) if r2 else "",
        "secp_t1": str(r2["t1"]) if r2 else "",
        "secp_t2": str(r2["t2"]) if r2 else "",
        "secp_xi": str(r2["xi"]) if r2 else "",
        "secp_twists_ok": r2["twist_order_ok"] if r2 else 0,
        "secp_orders": ",".join(str(v) for v in r2["assigned_orders"]) if r2 else "",
        "secp_case_ok": secp_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations[0],
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9262 in {elapsed:.3f}s; small_ok={small_ok} "
        f"twists={r1['twist_order_ok'] if r1 else 0}/6; secp_ok={secp_ok} "
        f"twists={r2['twist_order_ok'] if r2 else 0}/6; "
        f"violations={violations[0]}, verdict={out['hypothesis_verdict']}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
