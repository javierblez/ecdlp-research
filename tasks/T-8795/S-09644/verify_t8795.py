#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8795 (ECDLP.R413J0.H3):
BLS12 D = -3 CM norm and G1 cofactor validation.

Checks:
  - BLS12-381 (u = -0xd201000000010000): exact standard p and r constants,
    p(u) = (u-1)^2*r(u)/3 + u, t=u+1, h1=(u-1)^2/3,
    h1*r = p+1-t, CM norm 4p - t^2 = 3y^2 with y=(u-1)(2u^2-1)/3,
    scaled identity 4(3p)-3(u+1)^2 = ((u-1)(2u^2-1))^2,
    standard y^2=x^3+4 G1 generator on curve with unreduced [r]G=O and
    [r-1]G=-G (Hasse uniqueness then forces #E=h1*r).
  - Seven small prime BLS12 curves y^2=x^3+b (u = 4,-5,-38,-56,-62,100,
    118), each with exact p,r,h1,t,N=h1*r identities, CM norm
    4p-t^2=3y^2, primality of p,r, explicit on-curve point P, exact
    twist-order candidate match (all six CM twist orders from y and
    [N]P=O on two independent points), and direct Legendre point count
    for the two very small curves (p=727 and p=7207).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import sys
import time

P255 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R255 = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
U381 = -0xD201000000010000
G1X = 0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB
G1Y = 0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1
B381 = 4

# (u, b, Px, Py) for 7 small prime BLS12 curves.
SMALL_SEEDS = (
    (4, 7, 1, 673),
    (-5, 1, 1, 4833),
    (-38, 4, 2, 833127426),
    (-56, 4, 3, 4826538308),
    (-62, 2, 1, 12360476911),
    (100, 2, 3, 278211830156),
    (118, 3, 1, 884600761355),
)


def is_probable_prime(n, bases=None):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    if bases is None:
        bases = small
    for a in bases:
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


def bls_r(u):
    return u ** 4 - u ** 2 + 1


def bls_p(u):
    r = bls_r(u)
    num = (u - 1) ** 2 * r
    if num % 3 != 0:
        return None
    return num // 3 + u


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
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
    return r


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
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    res = None
    cur = P
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


def on_curve(P, p, b):
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def direct_point_count(p, b):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def find_distinct_points(p, b, count=4):
    pts = []
    seen = set()
    x = 0
    while len(pts) < count and x < 200:
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            if P not in seen:
                seen.add(P)
                pts.append(P)
        x += 1
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0

    # -------- BLS12-381 --------
    p381 = bls_p(U381)
    r381 = bls_r(U381)
    t381 = U381 + 1
    h1_381 = ((U381 - 1) ** 2) // 3
    y381_num = (U381 - 1) * (2 * U381 * U381 - 1)
    y381_int_ok = (y381_num % 3 == 0)
    y381 = y381_num // 3
    p381_matches = (p381 == P255)
    r381_matches = (r381 == R255)
    p381_probable_prime = is_probable_prime(p381)
    r381_probable_prime = is_probable_prime(r381)
    cofactor381_ok = (h1_381 * r381 == p381 + 1 - t381)
    cm_norm381_ok = (y381_int_ok and 4 * p381 - t381 * t381 == 3 * y381 * y381)
    scaled_cm381_ok = (
        4 * (3 * p381) - 3 * t381 * t381 == y381_num * y381_num
    )
    hasse381_ok = (t381 * t381 <= 4 * p381)
    G381 = (G1X, G1Y)
    g381_on = on_curve(G381, p381, B381)
    rG381 = ec_mul_unreduced(r381, G381, p381)
    rm1G381 = ec_mul_unreduced(r381 - 1, G381, p381)
    g381_order_ok = (
        rG381 is None and rm1G381 == (G381[0], (-G381[1]) % p381)
    )
    hasse_unique_381 = (r381 > 4 * math.isqrt(p381) + 4)
    bls381_ok = all([
        U381 % 3 == 1, p381_matches, r381_matches,
        p381_probable_prime, r381_probable_prime,
        h1_381 * r381 == p381 + 1 - t381,
        cofactor381_ok, cm_norm381_ok, scaled_cm381_ok,
        hasse381_ok, g381_on, g381_order_ok, hasse_unique_381,
    ])
    if not bls381_ok:
        violations += 1

    out = {
        "task": "T-8795",
        "theorem": "ECDLP.R413J0.H3",
        "bls12_381_u_str": str(U381),
        "bls12_381_p_hex": hex(p381),
        "bls12_381_r_hex": hex(r381),
        "bls12_381_p_matches_standard_ok": p381_matches,
        "bls12_381_r_matches_standard_ok": r381_matches,
        "bls12_381_p_probable_prime_ok": p381_probable_prime,
        "bls12_381_r_probable_prime_ok": r381_probable_prime,
        "bls12_381_t_str": str(t381),
        "bls12_381_h1_str": str(h1_381),
        "bls12_381_y_str": str(y381),
        "bls12_381_y_integer_ok": y381_int_ok,
        "bls12_381_g1_cofactor_eq_ok": cofactor381_ok,
        "bls12_381_cm_norm_ok": cm_norm381_ok,
        "bls12_381_scaled_cm_norm_ok": scaled_cm381_ok,
        "bls12_381_hasse_ok": hasse381_ok,
        "bls12_381_generator_on_curve_ok": g381_on,
        "bls12_381_unreduced_rG_O_ok": g381_order_ok,
        "bls12_381_hasse_unique_multiple_ok": hasse_unique_381,
        "bls12_381_all_ok": bls381_ok,
        "small_curves_total": len(SMALL_SEEDS),
        "small_curves_ok": 0,
        "small_primality_ok": 0,
        "small_identities_ok": 0,
        "small_cm_norm_ok": 0,
        "small_twist_match_ok": 0,
        "small_direct_count_ok": 0,
        "small_direct_count_tested": 0,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| u | p | r | h1 | t | b | CM norm | twist match | direct count |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---|---|---|", file=sys.stderr)

    for idx, (u, b, px, py) in enumerate(SMALL_SEEDS):
        pr = bls_p(u)
        rr = bls_r(u)
        if pr is None:
            violations += 1
            continue
        p, r = pr, rr
        t = u + 1
        h1_num = (u - 1) ** 2
        h1_int_ok = (h1_num % 3 == 0 and (u - 1) % 3 == 0)
        h1 = h1_num // 3 if h1_int_ok else 0
        N = h1 * r
        y_num = (u - 1) * (2 * u * u - 1)
        y_int_ok = (y_num % 3 == 0)
        y = y_num // 3 if y_int_ok else 0
        # Deterministic for p < 3.4e14 using first 7 prime bases.
        p_prime = is_probable_prime(p, bases=(2, 3, 5, 7, 11, 13, 17))
        r_prime = is_probable_prime(r, bases=(2, 3, 5, 7, 11, 13, 17))
        if p_prime:
            out["small_primality_ok"] += 1
        if r_prime:
            out["small_primality_ok"] += 1
        ident_ok = (
            h1_int_ok and y_int_ok and h1 * r == p + 1 - t
            and 3 * p == (u - 1) ** 2 * r + 3 * u
            and u % 3 == 1
        )
        if ident_ok:
            out["small_identities_ok"] += 1
        cm_ok = bool(y_int_ok and 4 * p - t * t == 3 * y * y
                     and 4 * (3 * p) - 3 * t * t == y_num * y_num)
        if cm_ok:
            out["small_cm_norm_ok"] += 1

        P = (px, py)
        P_on = on_curve(P, p, b)
        # Six CM twist candidate orders from 4p - t^2 = 3y^2.
        traces = [t, -t, (t + 3 * y) // 2, (-t - 3 * y) // 2,
                  (t - 3 * y) // 2, (-t + 3 * y) // 2]
        cand_orders = [p + 1 - tr for tr in traces]
        if len(set(cand_orders)) != 6 or N not in cand_orders:
            violations += 1
        pts = find_distinct_points(p, b, 4)
        twist_ok = False
        if P_on and len(pts) >= 2 and all(on_curve(Q, p, b) for Q in pts):
            all_N_ok = all(ec_mul_unreduced(N, Q, p) is None for Q in pts)
            # Every OTHER candidate twist order must fail on at least one
            # of the independent points, identifying #E=N uniquely among
            # the six CM sextic-twist orders.
            others_fail = True
            for M in cand_orders:
                if M == N:
                    continue
                if all(ec_mul_unreduced(M, Q, p) is None for Q in pts):
                    others_fail = False
                    break
            twist_ok = all_N_ok and others_fail
        if twist_ok:
            out["small_twist_match_ok"] += 1

        direct_ok = True
        direct_tested = False
        if p < 10000:
            direct_tested = True
            out["small_direct_count_tested"] += 1
            direct_ok = (direct_point_count(p, b) == N)
            if direct_ok:
                out["small_direct_count_ok"] += 1

        row_ok = all([p_prime, r_prime, ident_ok, cm_ok,
                      P_on, twist_ok, direct_ok])
        if row_ok:
            out["small_curves_ok"] += 1
        else:
            violations += 1
        out.update({
            f"s{idx}_u": u,
            f"s{idx}_p": p,
            f"s{idx}_r": r,
            f"s{idx}_h1": h1,
            f"s{idx}_t": t,
            f"s{idx}_b": b,
            f"s{idx}_N": N,
            f"s{idx}_p_probable_prime_ok": p_prime,
            f"s{idx}_r_probable_prime_ok": r_prime,
            f"s{idx}_identities_ok": ident_ok,
            f"s{idx}_cm_norm_ok": cm_ok,
            f"s{idx}_point_on_curve_ok": P_on,
            f"s{idx}_twist_order_match_ok": twist_ok,
            f"s{idx}_direct_count_ok": direct_ok if direct_tested else "n/a",
            f"s{idx}_row_ok": row_ok,
        })
        print(
            f"| {u} | {p} | {r} | {h1} | {t} | {b} | {cm_ok} | "
            f"{twist_ok} | {direct_ok if direct_tested else 'n/a'} |",
            file=sys.stderr,
        )

    nsmall = len(SMALL_SEEDS)
    supported = (
        violations == 0
        and bls381_ok
        and out["small_curves_ok"] == nsmall
        and out["small_primality_ok"] == 2 * nsmall
        and out["small_identities_ok"] == nsmall
        and out["small_cm_norm_ok"] == nsmall
        and out["small_twist_match_ok"] == nsmall
        and out["small_direct_count_ok"] == out["small_direct_count_tested"]
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8795 verification in {elapsed:.3f}s; "
        f"BLS12-381 ok={bls381_ok}; small={out['small_curves_ok']}/{nsmall}; "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
