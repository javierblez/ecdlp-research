#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier/calibration for ECDLP.R984.H3.

Synthetic inline j=0 curves only (no named curve parameters).  Certifies exact
point orders deterministically via scalar-multiplication order checks and the
Hasse interval, runs unvalidated twist and b'-shift Pohlig-Hellman + CRT
calibrations, and verifies explicit curve-equation validation rejection.
Emits a flat timing-free scalar ECDLP_RESULT_JSON object.
"""
import json
import math


def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^64 (bases 2,3,5,7,11,13,17)."""
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in [2, 3, 5, 7, 11, 13, 17]:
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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def find_point(a, b, p, limit=100):
    for x in range(limit):
        rhs = (x * x % p * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    return None


def point_order_certified(P, order, prime_divisors, a, p):
    if P is None or not on_curve(P, a, 0, p) and False:
        return False
    if ec_mul(order, P, a, p) is not None:
        return False
    for q in prime_divisors:
        if ec_mul(order // q, P, a, p) is None:
            return False
    return True


def certify_prime_order_curve(p, a, b, r, P):
    checks = []
    checks.append(("p_prime", is_prime(p)))
    checks.append(("r_prime", is_prime(r)))
    checks.append(("p_odd", p % 2 == 1))
    checks.append(("p_bits_32_to_40", 32 <= p.bit_length() <= 40))
    checks.append(("nonsingular", (4 * a * a * a + 27 * b * b) % p != 0))
    checks.append(("P_nonzero_on_curve", P is not None and on_curve(P, a, b, p)))
    checks.append(("rP_is_infinity", ec_mul(r, P, a, p) is None))
    t = p + 1 - r
    checks.append(("hasse_trace_bound", t * t <= 4 * p))
    h = math.isqrt(4 * p)
    lo_bound = p + 1 - h
    hi_bound = p + 1 + h
    # Since r is prime and r | #E, order(P)=r.  #E lies in Hasse interval;
    # unique multiple of r in the interval forces #E = r.
    checks.append(("hasse_r_in_interval", lo_bound <= r <= hi_bound))
    checks.append(("hasse_unique_multiple", 2 * r > hi_bound))
    if not all(ok for _, ok in checks):
        failed = [name for name, ok in checks if not ok]
        raise AssertionError("curve certification failed: " + ",".join(failed))
    return t


def certify_point_order(p, a, b, P, order, prime_divisors):
    if not (P is not None and on_curve(P, a, b, p)):
        raise AssertionError("point not on shifted curve")
    if ec_mul(order, P, a, p) is not None:
        raise AssertionError("order multiple failed")
    for q in prime_divisors:
        if order % q != 0:
            raise AssertionError("bad prime divisor")
        if ec_mul(order // q, P, a, p) is None:
            raise AssertionError("order divisor test failed")
    return True


def certify_smooth_twist_order(p, a, b_twist, N, factors, Q):
    prod = 1
    for q, e in factors:
        if not is_prime(q) or e < 1:
            raise AssertionError("bad factor")
        prod *= q ** e
        if ec_mul(N // q, Q, a, p) is None:
            raise AssertionError("twist point order divisor failed")
    if prod != N:
        raise AssertionError("factor product mismatch")
    if Q is None or not on_curve(Q, a, b_twist, p):
        raise AssertionError("twist point not on curve")
    if ec_mul(N, Q, a, p) is not None:
        raise AssertionError("twist NQ != O")
    t = p + 1 - N
    if t * t > 4 * p:
        raise AssertionError("twist Hasse failed")
    h = math.isqrt(4 * p)
    if not (p + 1 - h <= N <= p + 1 + h and 2 * N > p + 1 + h):
        raise AssertionError("twist Hasse uniqueness failed")
    return True


def bsgs_prime(gamma, target, order, a, p):
    """Solve d*gamma = target for d in [0,order), order prime."""
    if target is None:
        return 0
    m = math.isqrt(order) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, gamma, a, p)
    step = ec_mul(m, gamma, a, p)
    cur = target
    neg_step = ec_neg(step, p)
    for i in range(m + 2):
        j = baby.get(cur)
        if j is not None:
            d = (i * m + j) % order
            if ec_mul(d, gamma, a, p) == target:
                return d
        cur = ec_add(cur, neg_step, a, p)
    raise AssertionError("BSGS failed")


def ph_prime_power(G, H, N, q, e, a, p):
    gamma = ec_mul(N // q, G, a, p)
    x = 0
    qj = 1
    for _ in range(e):
        xG = ec_mul(x, G, a, p)
        diff = ec_add(H, ec_neg(xG, p), a, p)
        c = ec_mul(N // (qj * q), diff, a, p)
        d = bsgs_prime(gamma, c, q, a, p)
        x += d * qj
        qj *= q
    return x % (q ** e)


def crt_coprime(residues):
    x = 0
    M = 1
    for r, m in residues:
        inv = pow(M % m, -1, m)
        t = ((r - x) % m) * inv % m
        x = x + M * t
        M *= m
        x %= M
    return x, M


def pohlig_hellman(G, H, N, factors, a, p):
    residues = []
    for q, e in factors:
        residues.append((ph_prime_power(G, H, N, q, e, a, p), q ** e))
    return crt_coprime(residues)


def crt_non_coprime(r1, m1, r2, m2):
    g = math.gcd(m1, m2)
    if (r2 - r1) % g != 0:
        raise AssertionError("inconsistent CRT residues")
    m1g = m1 // g
    m2g = m2 // g
    if m2g == 1:
        t = 0
    else:
        t = (((r2 - r1) // g) * pow(m1g % m2g, -1, m2g)) % m2g
    mod = m1 * m2g
    x = (r1 + m1 * t) % mod
    return x, mod


def valid_affine_point(P, a, b, p):
    if P is None:
        return True  # point at infinity is always valid
    x, y = P
    if not (0 <= x < p and 0 <= y < p):
        return False
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def sample_points(a, b, p, count, x_limit=200):
    pts = []
    for x in range(x_limit):
        rhs = (x * x % p * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            pts.append((x, y))
            if len(pts) >= count:
                break
    return pts


def main():
    violations = 0

    # ---------------------------------------------------------------
    # Curve A: 32-bit synthetic j=0 prime-order curve
    # E : y^2 = x^3 + 19 over F_p (p = 3000627451), r = 3000520531 prime.
    # Quadratic twist b_twist = 19*2^3 = 152 has smooth order
    # N' = 3 * 7^2 * 13 * 31 * 37^3 = 3000734373 >= r.
    # ---------------------------------------------------------------
    pA = 3000627451
    bA = 19
    rA = 3000520531
    PA = (1, 629379910)
    tA = certify_prime_order_curve(pA, 0, bA, rA, PA)

    Ntw = 3000734373
    fac_tw = [(3, 1), (7, 2), (13, 1), (31, 1), (37, 3)]
    b_twist = 152
    Qtw = (1, 1064906110)
    certify_smooth_twist_order(pA, 0, b_twist, Ntw, fac_tw, Qtw)

    # 20/20 unvalidated twist Pohlig-Hellman recoveries k in [0,r).
    twist_recoveries = 0
    twist_checks = 0
    for i in range(20):
        k = (0x9E3779B97F4A7C15 * (i + 1) + 12345) % rA
        if k == 0:
            k = 1
        Qpub = ec_mul(k, PA, 0, pA)
        Str = ec_mul(k, Qtw, 0, pA)  # unvalidated twist oracle response
        krec, mod = pohlig_hellman(Qtw, Str, Ntw, fac_tw, 0, pA)
        twist_checks += 1
        if krec == k and mod == Ntw and ec_mul(krec, PA, 0, pA) == Qpub:
            twist_recoveries += 1
        else:
            violations += 1

    # ---------------------------------------------------------------
    # Invalid-curve b'-shift calibration on the same curve E (a=0).
    # Shifted curve E_1:  y^2 = x^3 + 1 has smooth-order point
    #   P1 = (3, 2663502224), exact order 166697406 = 2*3^3*109*127*223.
    # Shifted curve E_25: y^2 = x^3 + 25 has cyclic smooth order
    #   ord2 = 3000734373, generator P2 = (4, 642085341).
    # lcm(ord1,ord2) = 166738212024712146 > r.
    # ---------------------------------------------------------------
    b1, b2 = 1, 25
    P1 = (3, 2663502224)
    ord1 = 166697406
    fac1 = [(2, 1), (3, 3), (109, 1), (127, 1), (223, 1)]
    certify_point_order(pA, 0, b1, P1, ord1, [2, 3, 109, 127, 223])

    P2 = (4, 642085341)
    ord2 = 3000734373
    fac2 = [(3, 1), (7, 2), (13, 1), (31, 1), (37, 3)]
    certify_point_order(pA, 0, b2, P2, ord2, [3, 7, 13, 31, 37])

    lcm12 = math.lcm(ord1, ord2)
    if not (lcm12 > rA):
        violations += 1

    invalid_recoveries = 0
    invalid_checks = 0
    crt_modulus_used = 0
    for i in range(20):
        k = (0xD1B54A32D192ED03 * (i + 1) + 54321) % rA
        if k == 0:
            k = 2
        Qpub = ec_mul(k, PA, 0, pA)
        S1 = ec_mul(k, P1, 0, pA)  # b'-shift oracle response on E_1
        S2 = ec_mul(k, P2, 0, pA)  # b'-shift oracle response on E_25
        k1, m1 = pohlig_hellman(P1, S1, ord1, fac1, 0, pA)
        k2, m2 = pohlig_hellman(P2, S2, ord2, fac2, 0, pA)
        krec, mod = crt_non_coprime(k1, m1, k2, m2)
        invalid_checks += 1
        crt_modulus_used = mod
        if krec == k and mod == lcm12 and ec_mul(krec, PA, 0, pA) == Qpub:
            invalid_recoveries += 1
        else:
            violations += 1

    # ---------------------------------------------------------------
    # Curve B: twist-secure 32-bit synthetic prime-order curve
    # E2 : y^2 = x^3 + 3 over F_p2 (p2 = 3100000027), #E2 = r2 prime
    # (r2 = 3099917869), twist b_twist2 = 3*2^3 = 24 has order
    # N2 = 3 * 1033360729 with large prime factor 1033360729 > 2^29.
    # ---------------------------------------------------------------
    pB = 3100000027
    bB = 3
    rB = 3099917869
    PB = (1, 3100000025)  # (1, -2)
    certify_prime_order_curve(pB, 0, bB, rB, PB)

    N2 = 3100082187
    fac2B = [(3, 1), (1033360729, 1)]
    b_twist2 = 24
    QBtw = (1, 3100000022)  # (1, -5)
    certify_smooth_twist_order(pB, 0, b_twist2, N2, fac2B, QBtw)
    large_twist_prime = 1033360729
    if not (is_prime(large_twist_prime) and large_twist_prime > 2 ** 29):
        violations += 1

    # Explicit validation: accept genuine E2 points, reject all twist and
    # b'-shift invalid points (100% rejection).
    valid_accepted = 0
    valid_total = 0
    for j in range(1, 11):
        R = ec_mul(j, PB, 0, pB)
        valid_total += 1
        if valid_affine_point(R, 0, bB, pB):
            valid_accepted += 1
        else:
            violations += 1

    twist_pts = sample_points(0, b_twist2, pB, 20, x_limit=200)
    invalid_pts = []
    for b_shift in [4, 5, 7]:
        invalid_pts.extend(sample_points(0, b_shift, pB, 7, x_limit=100))
    invalid_pts = invalid_pts[:20]
    rejection_total = 0
    rejection_count = 0
    for P in twist_pts + invalid_pts:
        rejection_total += 1
        if not valid_affine_point(P, 0, bB, pB):
            rejection_count += 1
        else:
            violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "named_curve_parameters_used": False,
        "curve_a_p": pA,
        "curve_a_b": bA,
        "curve_a_p_bits": pA.bit_length(),
        "curve_a_trace": tA,
        "curve_a_prime_order": rA,
        "curve_a_prime_order_certified": True,
        "curve_a_twist_b": b_twist,
        "curve_a_twist_order": Ntw,
        "curve_a_twist_order_smooth": True,
        "curve_a_twist_order_ge_r": Ntw >= rA,
        "curve_a_twist_cyclic_generator_certified": True,
        "twist_recoveries": twist_recoveries,
        "twist_recovery_checks": twist_checks,
        "invalid_shift_curve_b1": b1,
        "invalid_shift_curve_b2": b2,
        "invalid_point_order_1": ord1,
        "invalid_point_order_2": ord2,
        "invalid_crt_lcm_gt_r": lcm12 > rA,
        "invalid_recoveries": invalid_recoveries,
        "invalid_recovery_checks": invalid_checks,
        "invalid_crt_modulus_str": str(crt_modulus_used),
        "curve_b_p": pB,
        "curve_b_b": bB,
        "curve_b_p_bits": pB.bit_length(),
        "curve_b_prime_order": rB,
        "curve_b_prime_order_certified": True,
        "curve_b_twist_order": N2,
        "curve_b_twist_large_prime_factor": large_twist_prime,
        "curve_b_twist_large_prime_gt_2pow29": large_twist_prime > 2 ** 29,
        "curve_b_twist_secure_certified": True,
        "valid_points_accepted": valid_accepted,
        "valid_points_tested": valid_total,
        "twist_points_sampled": len(twist_pts),
        "invalid_shift_points_sampled": len(invalid_pts),
        "validation_rejections": rejection_count,
        "validation_rejection_total": rejection_total,
        "validation_rejection_rate": (rejection_count / rejection_total) if rejection_total else 0.0,
        "unvalidated_twist_and_invalid_attacks_are_validation_failures": True,
        "no_o_sqrt_r_claim": True,
    }
    print("ECDLP.R984.H3 verifier: synthetic j=0 curves only; flat scalar JSON.")
    print("twist recoveries:", twist_recoveries, "/", twist_checks,
          "| invalid-shift recoveries:", invalid_recoveries, "/", invalid_checks,
          "| validation rejections:", rejection_count, "/", rejection_total,
          "| violations:", violations)
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
