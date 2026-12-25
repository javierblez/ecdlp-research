#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9192 (ECDLP.R418J0.H1):
KSS18 D=-3 CM norm and cofactor factorization.

Finds the first 5 integers w >= 1 with w = 2 mod 3 such that both
p(7w) = p_3(w)/3 and r(w) are (strong probable) prime, verifies the
CM norm identity 4p - t^2 = 3 y^2 and cofactor identity
p+1-t = c(w) r(w) with c(w)=343(7w^2+5w+1)/3, and for the smallest
prime w constructs a concrete j=0 curve y^2=x^3+b over F_p with a point
P satisfying [c(w) r(w)]P = O and a point of exact order c(w) r(w)
(hence exact curve order by the Hasse interval uniqueness), plus a
prime-order-r certificate for its cofactor image.

Primality tests use deterministic trial division by primes <= 2000 and
32-base Miller-Rabin strong probable-prime tests (reported as probable
primes, not formal proofs).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import sys
import time

SEED = 9192


def sieve(n):
    isp = [True] * (n + 1)
    isp[0] = isp[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if isp[i]:
            for j in range(i * i, n + 1, i):
                isp[j] = False
    return [i for i in range(2, n + 1) if isp[i]]


SMALL_PRIMES = sieve(2000)
MR_BASES = tuple(SMALL_PRIMES[:32])
MR_BASE_COUNT = len(MR_BASES)


def p3_poly(w):
    # p_3(w) = 3 p(7w)
    return (823543 * w ** 8 + 588245 * w ** 7 + 117649 * w ** 6 +
            88837 * w ** 5 + 64484 * w ** 4 + 12691 * w ** 3 +
            2401 * w ** 2 + 1763 * w + 343)


def r_poly(w):
    return 343 * w ** 6 + 37 * w ** 3 + 1


def t_poly(w):
    return 343 * w ** 4 + 16 * w + 1


def y3_poly(w):
    return 1715 * w ** 4 + 686 * w ** 3 + 94 * w + 37


def is_probable_prime(n):
    if n < 2:
        return False
    for sp in SMALL_PRIMES:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        if a >= n:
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


def factor_small_trial(n):
    fac = {}
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        rr = pow(n, (p + 1) // 4, p)
        return rr if rr * rr % p == n else None
    q = p - 1
    s = 0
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
    return r if r * r % p == n else None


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


def main():
    t0 = time.perf_counter()
    violations = 0

    # Find first 5 w >= 1, w = 2 mod 3, with p(7w) and r(w) prime.
    found = []
    w = 2
    w_checked = 0
    while len(found) < 5 and w < 100000:
        w_checked += 1
        p3v = p3_poly(w)
        if p3v % 3 != 0:
            violations += 1
        pv = p3v // 3
        rv = r_poly(w)
        if is_probable_prime(pv) and is_probable_prime(rv):
            found.append((w, pv, rv))
        w += 3
    found_five_ok = (len(found) == 5)
    if not found_five_ok:
        violations += 1

    # Verify CM norm and cofactor identities for all five parameters.
    norm_all_ok = True
    cofactor_all_ok = True
    c_all = []
    for (ww, pv, rv) in found:
        tv = t_poly(ww)
        y3v = y3_poly(ww)
        if y3v % 3 != 0:
            violations += 1
            norm_all_ok = False
            yv = 0
        else:
            yv = y3v // 3
        if 4 * pv - tv * tv != 3 * yv * yv:
            norm_all_ok = False
            violations += 1
        if 343 * (7 * ww * ww + 5 * ww + 1) % 3 != 0:
            cofactor_all_ok = False
            violations += 1
            cv = 0
        else:
            cv = 343 * (7 * ww * ww + 5 * ww + 1) // 3
        c_all.append(cv)
        if pv + 1 - tv != cv * rv:
            cofactor_all_ok = False
            violations += 1

    # Concrete curve construction for smallest prime w.
    w0, p0, r0 = found[0]
    c0 = c_all[0]
    t0p = t_poly(w0)
    y30 = y3_poly(w0)
    y0 = y30 // 3
    N0 = c0 * r0
    norm0_ok = (4 * p0 - t0p * t0p == 3 * y0 * y0 and y30 % 3 == 0)
    cofactor0_ok = (N0 == p0 + 1 - t0p)

    # Factor N0 prime divisors (c0 small enough for trial division; r0 prime).
    fac_c = factor_small_trial(c0)
    prime_divs_N = sorted(set(list(fac_c.keys()) + [r0]))
    factor_check_ok = True
    prod = 1
    for q, e in fac_c.items():
        prod *= q ** e
    if prod != c0 or not is_probable_prime(r0):
        factor_check_ok = False
        violations += 1

    ann_point = None
    ann_b = 0
    ann_x = 0
    exact_point = None
    exact_b = 0
    exact_x = 0
    exact_y = 0
    search_guard = 0
    for b in range(1, 30):
        if b % p0 == 0:
            continue
        for x in range(1, 30):
            search_guard += 1
            rhs = (pow(x, 3, p0) + b) % p0
            yy = mod_sqrt(rhs, p0)
            if yy is None or yy == 0:
                continue
            P = (x, yy)
            if ec_mul(N0, P, p0, b) is None:
                if ann_point is None:
                    ann_point = P
                    ann_b = b
                    ann_x = x
                if exact_point is None:
                    if all(ec_mul(N0 // q, P, p0, b) is not None
                           for q in prime_divs_N):
                        exact_point = P
                        exact_b = b
                        exact_x = x
                        exact_y = yy
        if exact_point is not None:
            break

    ann_ok = (ann_point is not None and
              (ann_point[1] ** 2 - (ann_point[0] ** 3 + ann_b)) % p0 == 0 and
              ec_mul(N0, ann_point, p0, ann_b) is None)
    exact_ok = (exact_point is not None and
                (exact_y * exact_y - (exact_x ** 3 + exact_b)) % p0 == 0 and
                ec_mul(N0, exact_point, p0, exact_b) is None and
                all(ec_mul(N0 // q, exact_point, p0, exact_b) is not None
                    for q in prime_divs_N))
    if not ann_ok:
        violations += 1
    if not exact_ok:
        violations += 1

    # Exact order N0 point + Hasse uniqueness gives curve order N0.
    hasse_bound = math.isqrt(4 * p0)
    hasse_unique_ok = (N0 > 2 * hasse_bound and
                       p0 + 1 - hasse_bound <= N0 <= p0 + 1 + hasse_bound)
    if not hasse_unique_ok:
        violations += 1

    # Prime-order-r cofactor image check for the annihilated point.
    G_r_ok = False
    if ann_point is not None:
        G = ec_mul(c0, ann_point, p0, ann_b)
        G_r_ok = (G is not None and ec_mul(r0, G, p0, ann_b) is None and
                  ec_mul(N0, ann_point, p0, ann_b) is None)
        if not G_r_ok:
            violations += 1

    all_ok = (
        violations == 0
        and found_five_ok
        and norm_all_ok and cofactor_all_ok
        and norm0_ok and cofactor0_ok
        and factor_check_ok
        and ann_ok and exact_ok
        and hasse_unique_ok and G_r_ok
    )
    out = {
        "task_id": "T-9192",
        "seed": SEED,
        "w_checked": w_checked,
        "found_five_w_ok": found_five_ok,
        "prime_w_list": ",".join(str(x[0]) for x in found),
        "prime_pair_count": len(found),
        "mr_base_count": MR_BASE_COUNT,
        "primality_method": "trial_division_2000_plus_32base_MR_probable",
        "norm_identity_all5_ok": norm_all_ok,
        "cofactor_identity_all5_ok": cofactor_all_ok,
        "w0": w0,
        "w0_p": str(p0),
        "w0_r": str(r0),
        "w0_c": c0,
        "w0_t": t0p,
        "w0_y3_div3": y0,
        "w0_p_bits": p0.bit_length(),
        "w0_r_bits": r0.bit_length(),
        "w0_norm_ok": norm0_ok,
        "w0_cofactor_ok": cofactor0_ok,
        "w0_N": str(N0),
        "w0_c_factorization": "*".join(
            f"{q}^{e}" if e > 1 else str(q) for q, e in sorted(fac_c.items())),
        "w0_factor_check_ok": factor_check_ok,
        "ann_point_b": ann_b,
        "ann_point_x": ann_x,
        "ann_point_y": str(ann_point[1]) if ann_point else "",
        "ann_point_N_annihilated_ok": ann_ok,
        "ann_point_cofactor_image_r_ok": G_r_ok,
        "exact_order_b": exact_b,
        "exact_order_x": exact_x,
        "exact_order_y": str(exact_y) if exact_point else "",
        "exact_order_N_with_factor_checks_ok": exact_ok,
        "hasse_unique_order_N_ok": hasse_unique_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    # Add per-w p/r bit lengths and strings for all five found values.
    for idx, (ww, pv, rv) in enumerate(found):
        out[f"found{idx}_w"] = ww
        out[f"found{idx}_p"] = str(pv)
        out[f"found{idx}_r"] = str(rv)
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9192 in {elapsed:.3f}s; w_checked={w_checked}, "
        f"found_w={[x[0] for x in found]}, w0={w0}, "
        f"p_bits={p0.bit_length()}, r_bits={r0.bit_length()}, "
        f"N==p+1-t:{cofactor0_ok}, norm:{norm0_ok}, ann:{ann_ok}, "
        f"exact_order:{exact_ok}, hasse_unique:{hasse_unique_ok}, "
        f"G_r:{G_r_ok}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
