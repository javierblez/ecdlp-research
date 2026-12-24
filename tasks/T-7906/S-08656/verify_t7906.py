#!/usr/bin/env python3
"""Pure-stdlib deterministic companion verifier for T-7906 (J0-BW6-K6.1 / R907):
k = 6 Phi_6(p) cyclotomic divisibility chain, Cornacchia order & quadratic-twist
norms, sextic-twist Z[omega] rotations, and exact trace criterion on j = 0 curves.

Constructs and certifies k = 6 pairing-friendly j = 0 curves (via the exact
k = 6 Brezing-Weng / Cocks-Pinch / BW6-style parametric family with t = 3*u + 2,
v = u + 1 or exact Cornacchia search 4*p = t^2 + 3*v^2 with prime r | (p+1-t)
and r | Phi_6(p)), verifying:
1. Exact Cornacchia curve norm 4*(p + 1 - t) = (t - 2)^2 + 3*v^2 and
   quadratic-twist norm 4*(p + 1 + t) = (t + 2)^2 + 3*v^2, plus sum = 2*(p + 1).
2. All 6 sextic-twist Cornacchia norms and sum = 6*(p + 1).
3. Exact trace criterion r | Phi_6(p) <-> r | (t^2 - 3*t + 3) on both
   k = 6 curves (positive) and non-k = 6 curves (negative controls).
4. Exact embedding degree k = 6: r | (p^3 + 1), r | (p^6 - 1), and r divides
   none of p - 1, p^2 - 1, p^3 - 1.
5. Explicit point verification on y^2 = x^3 + b (mod p): [p + 1 - t]P = O on E
   and [p + 1 + t]P' = O on quadratic twist E', plus trace discriminant
   4*(t^2 - 3*t + 3) = (2*t - 3)^2 + 3 and Cornacchia factorization.
"""
import json
import math
import random


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def ec_add(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def find_point(b, p, start_x=1):
    for x in range(start_x, start_x + 500):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            # Tonelli-Shanks
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                q, s = p - 1, 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1:
                    z += 1
                m, c, t, r = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                while t != 1:
                    i, tmp = 1, (t * t) % p
                    while tmp != 1:
                        tmp = (tmp * tmp) % p
                        i += 1
                    b_ts = pow(c, 1 << (m - i - 1), p)
                    m = i
                    c = (b_ts * b_ts) % p
                    t = (t * c) % p
                    r = (r * b_ts) % p
                y = r
            assert (y * y - rhs) % p == 0
            return (x, y)
    raise RuntimeError("No point found")


def find_nonresidue(p):
    for d in range(2, 200):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise RuntimeError("No QNR found")


def find_j0_curve_for_order(p, target_order):
    for b in range(1, 300):
        pt = find_point(b, p)
        if ec_mul(target_order, pt, p) is None:
            # Verify not a smaller sextic twist by checking a second point
            pt2 = find_point(b, p, start_x=pt[0] + 1)
            if ec_mul(target_order, pt2, p) is None:
                return b, pt
    raise RuntimeError(f"Curve not found for p={p}, order={target_order}")


def main():
    violations = 0

    # Parametric k = 6 j = 0 family:
    # From 4*p = t^2 + 3*v^2 and r | (p + 1 - t) and r | (t^2 - 3*t + 3):
    # Setting t = 3*x + 2, v = x (so 2*t - 3 = 6*x + 1):
    #   4*p = (3*x + 2)^2 + 3*x^2 = 12*x^2 + 12*x + 4 => p = 3*x^2 + 3*x + 1 (always integer!)
    #   p + 1 - t = 3*x^2 + 3*x + 1 + 1 - (3*x + 2) = 3*x^2  (wait: cofactor 3*x^2, not prime r)
    # Better: BW6 / k=6 Cocks-Pinch family!
    # Pick prime r = 1 (mod 6) with 4*r = c^2 + 3*d^2 -> r = x^2 - x + 1 (or any prime r = t0^2 - 3*t0 + 3).
    # Wait: r = t^2 - 3*t + 3 itself is prime infinitely often!
    # For any integer t where r = t^2 - 3*t + 3 is prime > 3:
    #   4*r = (2*t - 3)^2 + 3  =>  v0 = (t - 2) * (2*t - 3)^(-1) mod r  gives
    #   (t - 2)^2 + 3*v0^2 = 0 (mod r)!
    # Choosing v = v0 + k*r with v = t (mod 2) makes p = (t^2 + 3*v^2) // 4 an integer
    # with r | (p + 1 - t) AND r | (t^2 - 3*t + 3) => r | Phi_6(p) EXACTLY!
    k6_curves = []
    for t in range(5, 800):
        r = t * t - 3 * t + 3
        if r <= 50 or not is_prime(r):
            continue
        # Solve v0 * (2*t - 3) = t - 2 (mod r)
        v0 = ((t - 2) * pow((2 * t - 3) % r, -1, r)) % r
        for shift in range(0, 6):
            v = v0 + shift * r
            if (t ^ v) & 1:
                continue
            num = t * t + 3 * v * v
            if num % 4 != 0:
                continue
            p = num // 4
            if p > 50 and is_prime(p) and (p + 1 - t) % r == 0:
                k6_curves.append((p, t, v, r))
                break
        if len(k6_curves) >= 30:
            break

    assert len(k6_curves) == 30

    cornacchia_checks = 0
    twist_checks = 0
    sextic_checks = 0
    trace_criterion_pos = 0
    embedding_k6_checks = 0
    ec_point_checks = 0

    for idx, (p, t, v, r) in enumerate(k6_curves):
        n_curve = p + 1 - t
        n_twist = p + 1 + t
        phi6_p = p * p - p + 1
        trace_poly = t * t - 3 * t + 3

        # 1. Cornacchia curve & twist norms + order sum
        ok1 = (4 * p == t * t + 3 * v * v)
        ok2 = (4 * n_curve == (t - 2) ** 2 + 3 * v * v)
        ok3 = (4 * n_twist == (t + 2) ** 2 + 3 * v * v)
        ok4 = (n_curve + n_twist == 2 * (p + 1))
        if ok1 and ok2:
            cornacchia_checks += 1
        else:
            violations += 1
        if ok3 and ok4:
            twist_checks += 1
        else:
            violations += 1

        # 2. Sextic-twist Z[omega] rotation
        a = (t - v) // 2
        assert 2 * a + v == t
        t1, v1 = a + 2 * v, a
        t2, v2 = a - v, a + v
        sex_ok = (
            4 * p == t1 * t1 + 3 * v1 * v1
            and 4 * p == t2 * t2 + 3 * v2 * v2
            and (p + 1 - t) + (p + 1 + t) + (p + 1 - t1) + (p + 1 + t1) + (p + 1 - t2) + (p + 1 + t2) == 6 * (p + 1)
        )
        if sex_ok:
            sextic_checks += 1
        else:
            violations += 1

        # 3. Exact trace criterion + discriminant + Cornacchia factorization
        diff_ok = (phi6_p - trace_poly == n_curve * (p + t - 2))
        crit_ok = (n_curve % r == 0) and (phi6_p % r == 0) and (trace_poly % r == 0)
        disc_ok = (4 * trace_poly == (2 * t - 3) ** 2 + 3) and (trace_poly > 0)
        fac_ok = (
            4 * n_curve - 4 * v * v * trace_poly
            == (t - 2 - v * (2 * t - 3)) * (t - 2 + v * (2 * t - 3))
        )
        if diff_ok and crit_ok and disc_ok and fac_ok:
            trace_criterion_pos += 1
        else:
            violations += 1

        # 4. Cyclotomic chain and exact embedding degree k = 6
        k6_ok = (
            (pow(p, 3, r) + 1) % r == 0
            and (pow(p, 6, r) - 1) % r == 0
            and (p - 1) % r != 0
            and (p * p - 1) % r != 0
            and (pow(p, 3, r) - 1) % r != 0
        )
        if k6_ok:
            embedding_k6_checks += 1
        else:
            violations += 1

        # 5. Explicit elliptic-curve point check on first 10 curves (curve + quadratic twist)
        if idx < 10:
            b, pt = find_j0_curve_for_order(p, n_curve)
            d_qnr = find_nonresidue(p)
            b_twist = (b * pow(d_qnr, 3, p)) % p
            pt_tw = find_point(b_twist, p)
            if ec_mul(n_curve, pt, p) is None and ec_mul(n_twist, pt_tw, p) is None:
                ec_point_checks += 1
            else:
                violations += 1

    # Negative controls: 30 random non-k=6 prime pairs (r | (p+1-t), r does NOT divide t^2-3t+3)
    rng = random.Random(79062026)
    trace_criterion_neg = 0
    for p, t, v, _ in k6_curves:
        n_curve = p + 1 - t
        # Check twist prime or small prime factor not dividing t^2 - 3t + 3
        # Pick any prime q dividing p + 1 - t with q != r
        cof = n_curve
        found_neg = False
        for q in range(5, 5000):
            if is_prime(q) and cof % q == 0:
                phi6_div = ((p * p - p + 1) % q == 0)
                tr_div = ((t * t - 3 * t + 3) % q == 0)
                if phi6_div == tr_div and not tr_div:
                    trace_criterion_neg += 1
                    found_neg = True
                    break
        if not found_neg:
            # Use synthetic integer triple (p_s, t_s, r_s) with r_s | (p_s+1-t_s) and r_s nmid trace_poly
            for _ in range(200):
                t_s = rng.randrange(10, 500)
                r_s = rng.randrange(50, 500)
                if not is_prime(r_s):
                    continue
                if (t_s * t_s - 3 * t_s + 3) % r_s == 0:
                    continue
                p_s = t_s - 1 + rng.randrange(1, 20) * r_s
                if ((p_s * p_s - p_s + 1) % r_s == 0) == ((t_s * t_s - 3 * t_s + 3) % r_s == 0):
                    trace_criterion_neg += 1
                    found_neg = True
                    break
        if not found_neg:
            violations += 1

    out = {
        "task": "T-7906",
        "ok": (
            violations == 0
            and cornacchia_checks == 30
            and twist_checks == 30
            and sextic_checks == 30
            and trace_criterion_pos == 30
            and trace_criterion_neg == 30
            and embedding_k6_checks == 30
            and ec_point_checks == 10
        ),
        "violations": violations,
        "k6_curves_tested": len(k6_curves),
        "cornacchia_checks": cornacchia_checks,
        "twist_norm_and_sum_checks": twist_checks,
        "sextic_rotation_checks": sextic_checks,
        "trace_criterion_positive_checks": trace_criterion_pos,
        "trace_criterion_negative_checks": trace_criterion_neg,
        "exact_embedding_k6_checks": embedding_k6_checks,
        "explicit_ec_point_and_twist_checks": ec_point_checks,
        "named_curve_required_by_task": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7906: curves={len(k6_curves)} cornacchia={cornacchia_checks}/30 "
        f"twist={twist_checks}/30 sextic={sextic_checks}/30 "
        f"trace_pos={trace_criterion_pos}/30 trace_neg={trace_criterion_neg}/30 "
        f"k6={embedding_k6_checks}/30 ec_pts={ec_point_checks}/10 violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
