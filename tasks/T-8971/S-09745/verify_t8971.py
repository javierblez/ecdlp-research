#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8971:
Commutativity of the 2- and 3-isogeny diamond on E64 : y^2 = x^3 + 64.

For the first 20 primes p = 1 (mod 3), p >= 1009 (1009..1279):
  - verifies T2 = (-4, 0) has order 2 and T3 = (0, 8) has order 3 on
    E64 over F_p;
  - implements Velu's general short-Weierstrass isogeny formulas
    (t_Q = 3 x_Q^2 + a, u_Q = 2 y_Q^2, w_Q = u_Q + x_Q t_Q,
     a' = a - 5 sum t_Q, b' = b - 7 sum w_Q,
     x' = x + sum (x(P+Q) - x(Q)), y' = y + sum (y(P+Q) - y(Q)));
  - constructs path A phi2 then phi3': E64 -> E2 -> E6A and path B
    phi3 then phi2': E64 -> E3 -> E6B;
  - verifies both codomains have j = 54000 mod p and exact group orders
    equal to #E64(F_p);
  - verifies both composite 6-isogenies annihilate exactly the same
    cyclic order-6 kernel <T2 + T3> by exhaustive point enumeration, and
    that every non-kernel image lies on the corresponding codomain.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import sys
import time

P_MIN = 1009
NUM_PRIMES = 20
A0 = 0
B0 = 64
J_EXPECTED = 54000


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


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p, a):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    res = None
    cur = P
    m = k
    while m > 0:
        if m & 1:
            res = ec_add(res, cur, p, a)
        cur = ec_add(cur, cur, p, a)
        m >>= 1
    return res


def aff_points(p, a, b):
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        ylo = min(y, p - y)
        pts.append((x, ylo))
        if ylo != 0:
            pts.append((x, p - ylo))
    return pts


def point_count_legendre(p, a, b):
    total = p + 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs != 0:
            total += 1 if pow(rhs, exp, p) == 1 else -1
    return total


def j_invariant(p, a, b):
    disc = (4 * pow(a, 3, p) + 27 * b * b) % p
    if disc == 0:
        return None
    return (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p


def velu_curve(p, a, b, kernel):
    """Velu codomain coefficients for short Weierstrass kernel (nonzero pts)."""
    sum_t = 0
    sum_w = 0
    for (xq, yq) in kernel:
        tq = (3 * xq * xq + a) % p
        uq = (2 * yq * yq) % p
        wq = (uq + xq * tq) % p
        sum_t = (sum_t + tq) % p
        sum_w = (sum_w + wq) % p
    ap = (a - 5 * sum_t) % p
    bp = (b - 7 * sum_w) % p
    return ap, bp


def velu_map(P, p, a, kernel):
    if P is None:
        return None
    for Q in kernel:
        if P == Q:
            return None
    x, y = P
    X = x
    Y = y
    for Q in kernel:
        PQ = ec_add(P, Q, p, a)
        if PQ is None:
            return None
        X = (X + PQ[0] - Q[0]) % p
        Y = (Y + PQ[1] - Q[1]) % p
    return (X, Y)


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def cyclic_kernel_6(p, a, S):
    """Return set {O, S, ..., 5S} for a point S of exact order 6."""
    ker = set()
    cur = None
    for _ in range(6):
        ker.add(cur)
        cur = ec_add(cur, S, p, a)
    return ker


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = []
    p = P_MIN
    while len(primes) < NUM_PRIMES:
        if p % 3 == 1 and is_prime(p):
            primes.append(p)
        p += 2
    if len(primes) != NUM_PRIMES or primes[0] != 1009:
        violations += 1

    total_points = 0
    total_kernel_A = 0
    total_kernel_B = 0
    all_torsion_ok = True
    all_j_ok = True
    all_orders_ok = True
    all_kernel_A_ok = True
    all_kernel_B_ok = True
    all_kernel_equal_ok = True
    all_images_on_curve_ok = True
    all_codomain_j_ok = True
    all_singular_free_ok = True

    out = {
        "task": "T-8971",
        "primes_total": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "expected_j": J_EXPECTED,
        "total_points_tested": 0,
        "total_kernel_A_size": 0,
        "total_kernel_B_size": 0,
        "all_t2_order2_ok": True,
        "all_t3_order3_ok": True,
        "all_s_order6_ok": True,
        "all_codomain_j_54000_ok": True,
        "all_codomain_nonsingular_ok": True,
        "all_orders_equal_ok": True,
        "all_kernel_A_exact_order6_ok": True,
        "all_kernel_B_exact_order6_ok": True,
        "all_kernels_equal_ok": True,
        "all_composite_images_on_codomain_ok": True,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| # | p | #E | j(E6A) | j(E6B) | kerA | kerB | T2 | T3 | S | ok |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|", file=sys.stderr)

    for idx, prime in enumerate(primes):
        a = A0
        b = B0 % prime
        T2 = ((-4) % prime, 0)
        T3 = (0, 8 % prime)
        on_T2 = on_curve(T2, prime, a, b)
        on_T3 = on_curve(T3, prime, a, b)
        t2_order2 = ec_mul_unreduced(2, T2, prime, a) is None and T2 is not None
        t3_order3 = (ec_mul_unreduced(3, T3, prime, a) is None
                     and T3 is not None
                     and ec_mul_unreduced(1, T3, prime, a) is not None)
        torsion_ok = on_T2 and on_T3 and t2_order2 and t3_order3
        if not (on_T2 and t2_order2):
            out["all_t2_order2_ok"] = False
            violates = True
        else:
            violates = False
        if not (on_T3 and t3_order3):
            out["all_t3_order3_ok"] = False
            violates = True
        if violates:
            violations += 1
            all_torsion_ok = False

        S = ec_add(T2, T3, prime, a)
        order6_spots = [ec_mul_unreduced(k, S, prime, a) for k in range(1, 7)]
        s_order6 = (order6_spots[5] is None
                    and all(order6_spots[k - 1] is not None for k in range(1, 6)))
        if not s_order6:
            out["all_s_order6_ok"] = False
            violations += 1

        # Path A: phi2 (kernel T2), then phi3' (kernel <phi2(T3)>).
        K2 = [T2]
        a2, b2 = velu_curve(prime, a, b, K2)
        Q3 = velu_map(T3, prime, a, K2)
        K3_on_E2 = [Q3, ec_neg(Q3, prime)] if Q3 is not None else []
        a6A, b6A = velu_curve(prime, a2, b2, K3_on_E2)

        # Path B: phi3 (kernel T3), then phi2' (kernel <phi3(T2)>).
        K3 = [T3, ec_neg(T3, prime)]
        a3, b3 = velu_curve(prime, a, b, K3)
        Q2 = velu_map(T2, prime, a, K3)
        K2_on_E3 = [Q2] if Q2 is not None else []
        a6B, b6B = velu_curve(prime, a3, b3, K2_on_E3)

        jA = j_invariant(prime, a6A, b6A)
        jB = j_invariant(prime, a6B, b6B)
        j_exp = J_EXPECTED % prime
        jA_ok = (jA == j_exp)
        jB_ok = (jB == j_exp)
        if not (jA_ok and jB_ok):
            out["all_codomain_j_54000_ok"] = False
            violations += 1

        discA = (4 * pow(a6A, 3, prime) + 27 * b6A * b6A) % prime
        discB = (4 * pow(a6B, 3, prime) + 27 * b6B * b6B) % prime
        nonsing_ok = (discA != 0 and discB != 0)
        if not nonsing_ok:
            out["all_codomain_nonsingular_ok"] = False
            violations += 1

        N0 = point_count_legendre(prime, a, b)
        NA = point_count_legendre(prime, a6A, b6A)
        NB = point_count_legendre(prime, a6B, b6B)
        orders_ok = (N0 == NA and N0 == NB)
        if not orders_ok:
            out["all_orders_ok"] = False
            violations += 1

        pts = aff_points(prime, a, b)
        if len(pts) != N0:
            violations += 1
            all_orders_ok = False
        expected_kernel = cyclic_kernel_6(prime, a, S)

        kernel_A = set()
        kernel_B = set()
        images_ok = True
        for P in pts:
            PA1 = velu_map(P, prime, a, K2)
            PA2 = velu_map(PA1, prime, a2, K3_on_E2)
            PB1 = velu_map(P, prime, a, K3)
            PB2 = velu_map(PB1, prime, a3, K2_on_E3)
            if PA2 is None:
                kernel_A.add(P)
            elif not on_curve(PA2, prime, a6A, b6A):
                images_ok = False
                violations += 1
            if PB2 is None:
                kernel_B.add(P)
            elif not on_curve(PB2, prime, a6B, b6B):
                images_ok = False
                violations += 1
        if not images_ok:
            out["all_composite_images_on_codomain_ok"] = False

        kerA_ok = (kernel_A == expected_kernel)
        kerB_ok = (kernel_B == expected_kernel)
        ker_eq_ok = (kernel_A == kernel_B)
        if not kerA_ok:
            out["all_kernel_A_exact_order6_ok"] = False
            violations += 1
            all_kernel_A_ok = False
        if not kerB_ok:
            out["all_kernel_B_exact_order6_ok"] = False
            violations += 1
            all_kernel_B_ok = False
        if not ker_eq_ok:
            out["all_kernels_equal_ok"] = False
            violations += 1
            all_kernel_equal_ok = False

        total_points += len(pts)
        total_kernel_A += len(kernel_A)
        total_kernel_B += len(kernel_B)

        ok_p = (torsion_ok and s_order6 and jA_ok and jB_ok
                and nonsing_ok and orders_ok and len(pts) == N0
                and kerA_ok and kerB_ok and ker_eq_ok and images_ok)
        out.update({
            f"p{idx}": prime,
            f"order{idx}": N0,
            f"jA{idx}": jA if jA is not None else -1,
            f"jB{idx}": jB if jB is not None else -1,
            f"kerA_size{idx}": len(kernel_A),
            f"kerB_size{idx}": len(kernel_B),
            f"kernel_exact_ok{idx}": kerA_ok and kerB_ok and ker_eq_ok,
            f"orders_equal_ok{idx}": orders_ok,
            f"j_ok{idx}": jA_ok and jB_ok,
            f"torsion_ok{idx}": torsion_ok,
            f"s_order6_ok{idx}": s_order6,
            f"images_ok{idx}": images_ok,
            f"ok{idx}": ok_p,
        })
        print(
            f"| {idx} | {prime} | {N0} | {jA} | {jB} | {len(kernel_A)} | "
            f"{len(kernel_B)} | {t2_order2} | {t3_order3} | {s_order6} | {ok_p} |",
            file=sys.stderr,
        )

    out["total_points_tested"] = total_points
    out["total_kernel_A_size"] = total_kernel_A
    out["total_kernel_B_size"] = total_kernel_B

    all_flags = (
        out["all_t2_order2_ok"]
        and out["all_t3_order3_ok"]
        and out["all_s_order6_ok"]
        and out["all_codomain_j_54000_ok"]
        and out["all_codomain_nonsingular_ok"]
        and out["all_orders_equal_ok"]
        and out["all_kernel_A_exact_order6_ok"]
        and out["all_kernel_B_exact_order6_ok"]
        and out["all_kernels_equal_ok"]
        and out["all_composite_images_on_codomain_ok"]
    )
    supported = (
        violations == 0
        and len(primes) == NUM_PRIMES
        and total_points > 0
        and total_kernel_A == 6 * NUM_PRIMES
        and total_kernel_B == 6 * NUM_PRIMES
        and all_flags
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8971 verification in {elapsed:.3f}s; "
        f"primes={len(primes)}, points={total_points}, "
        f"kernelsA={total_kernel_A}, kernelsB={total_kernel_B}, "
        f"j_ok={out['all_codomain_j_54000_ok']}, "
        f"orders_ok={out['all_orders_equal_ok']}, "
        f"kernel_equal_ok={out['all_kernels_equal_ok']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not supported:
        sys.exit(1)


if __name__ == "__main__":
    main()
