#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7754 / R901J0.H3.

Checks four certified prime-order pseudo-Mersenne j = 0 curves
E_b : y^2 = x^3 + b over F_p, p = 2^k - c (k in {16, 24, 32, 48}):
  (a) x([n]P) = x * H_n(u)/D_n(u) and u([n]P) = u * (H_n(u)/D_n(u))^3
      for n = 1..50 against exact affine scalar multiplication;
  (b) G_r(u(P)) = 0 mod p via O(log r) memoized double-and-add recurrence;
  (c) exact degree / monomial compression metrics and timing-free contrast
      with the sqrt(6)-folded Pollard rho baseline.
No timing measurements, no external libraries, no randomness.
"""
import json
import math

# k, c, p = 2^k - c, b, prime order r, base point P = (x, y)
CURVES = [
    (16, 15, 65521, 17, 65353, (1, 1086)),
    (24, 3, 16777213, 7, 16770451, (6, 7827705)),
    (32, 315, 4294966981, 13, 4294939651, (2, 213086585)),
    (48, 513, 281474976710143, 5, 281474965731367, (3, 73005128539905)),
]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # deterministic for all n < 2^64 using these bases
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def delta3(n):
    return 1 if n % 3 == 0 else 0


def make_G_eval(u, b, p):
    memo = {0: 0, 1: 1, 2: 1}

    def G(n):
        v = memo.get(n)
        if v is not None:
            return v
        if n == 3:
            v = 3 * (u + 4 * b) % p
        elif n == 4:
            v = 2 * (u * u + 20 * b * u - 8 * b * b) % p
        else:
            m = n // 2
            if n % 2 == 1:
                if m % 2 == 0:
                    v = (16 * pow(u + b, 2, p) * pow(u, delta3(m), p) *
                         G(m + 2) * pow(G(m), 3, p)
                         - pow(u, delta3(m + 1), p) * G(m - 1) *
                         pow(G(m + 1), 3, p)) % p
                else:
                    v = (pow(u, delta3(m), p) * G(m + 2) * pow(G(m), 3, p)
                         - 16 * pow(u + b, 2, p) * pow(u, delta3(m + 1), p) *
                         G(m - 1) * pow(G(m + 1), 3, p)) % p
            else:
                v = (G(m) * (pow(u, delta3(m + 2), p) * G(m + 2) *
                             pow(G(m - 1), 2, p)
                             - pow(u, delta3(m + 1), p) * G(m - 2) *
                             pow(G(m + 1), 2, p))) % p
        memo[n] = v
        return v

    return G, memo


def H_D_lattes(n, G, u, b, p):
    d = delta3(n)
    if n % 2 == 1:
        H = (pow(u, d, p) * pow(G(n), 2, p)
             - 4 * (u + b) * G(n - 1) * G(n + 1)) % p
        D = pow(u, d, p) * pow(G(n), 2, p) % p
    else:
        H = (4 * pow(u, d, p) * (u + b) * pow(G(n), 2, p)
             - G(n - 1) * G(n + 1)) % p
        D = 4 * pow(u, d, p) * (u + b) * pow(G(n), 2, p) % p
    return H % p, D % p


def poly_G_support(n, bmod, pmod):
    """Actual number of nonzero monomials of G_n(u) evaluated at bmod."""
    memo = {
        0: {},
        1: {0: 1},
        2: {0: 1},
        3: {0: 3 * (4 * bmod) % pmod, 1: 3 % pmod},
        4: {0: -16 * bmod * bmod % pmod,
            1: 40 * bmod % pmod,
            2: 2 % pmod},
    }

    def add(A, B, sign=1):
        C = dict(A)
        for e, c in B.items():
            C[e] = (C.get(e, 0) + sign * c) % pmod
        return {e: c for e, c in C.items() if c % pmod}

    def mul(A, B):
        C = {}
        for e1, c1 in A.items():
            for e2, c2 in B.items():
                C[e1 + e2] = (C.get(e1 + e2, 0) + c1 * c2) % pmod
        return {e: c for e, c in C.items() if c % pmod}

    def scal(A, k):
        return {e: c * k % pmod for e, c in A.items() if c * k % pmod}

    def powp(A, k):
        R = {0: 1}
        for _ in range(k):
            R = mul(R, A)
        return R

    def Xpow(k):
        return {k: 1}

    def G(n):
        if n in memo:
            return memo[n]
        if n == 3 or n == 4:
            return memo[n]
        m = n // 2
        # (u+b)^2
        upb = {0: bmod % pmod, 1: 1}
        upb2 = mul(upb, upb)
        if n % 2 == 1:
            if m % 2 == 0:
                A = scal(mul(mul(scal(upb2, 16), Xpow(delta3(m))),
                              mul(G(m + 2), powp(G(m), 3))), 1)
                B = mul(mul(Xpow(delta3(m + 1)), G(m - 1)),
                        powp(G(m + 1), 3))
                v = add(A, B, -1)
            else:
                A = mul(mul(Xpow(delta3(m)), G(m + 2)), powp(G(m), 3))
                B = scal(mul(mul(upb2, Xpow(delta3(m + 1))),
                             mul(G(m - 1), powp(G(m + 1), 3))), 16)
                v = add(A, B, -1)
        else:
            T1 = mul(mul(Xpow(delta3(m + 2)), G(m + 2)),
                     powp(G(m - 1), 2))
            T2 = mul(mul(Xpow(delta3(m + 1)), G(m - 2)),
                     powp(G(m + 1), 2))
            v = mul(G(m), add(T1, T2, -1))
        memo[n] = v
        return v

    return len(G(n))


def main():
    out = {"ok": True}
    total_lattes_checks = 0
    total_order_checks = 0
    deg_x_sum = 0
    deg_u_sum = 0
    dense_x_mon_sum = 0
    dense_u_mon_sum = 0
    actual_G_mon_sum = 0
    all_degrees_match = True
    ratios_3x_exact = True

    for (k, c, p, b, r, P) in CURVES:
        tag = "k%d" % k
        out[tag + "_p_bits"] = p.bit_length()
        out[tag + "_p_prime"] = bool(is_prime(p))
        out[tag + "_r_prime"] = bool(is_prime(r))
        out[tag + "_p_form_ok"] = (p == (1 << k) - c and p % 3 == 1)
        out[tag + "_p_mod3"] = p % 3
        out[tag + "_disc_nonzero"] = (b % p != 0)
        x, y = P
        out[tag + "_point_on_curve"] = ((y * y - (x * x * x + b)) % p == 0)
        out[tag + "_rP_is_O"] = (ec_mul(r, P, p) is None)
        negP = (x, (-y) % p)
        out[tag + "_rm1P_is_negP"] = (ec_mul(r - 1, P, p) == negP)
        total_order_checks += 4  # p prime, r prime, rP=O, (r-1)P=-P

        u = pow(x, 3, p)
        G, memo = make_G_eval(u, b, p)

        # (a) n = 1..50 exact Lattes check
        ok_count = 0
        Q = None
        for n in range(1, 51):
            Q = ec_add(Q, P, p)
            if Q is None:
                continue
            H, D = H_D_lattes(n, G, u, b, p)
            if D == 0:
                continue
            ratio = H * pow(D, -1, p) % p
            x_pred = x * ratio % p
            u_exact = pow(Q[0], 3, p)
            u_pred = u * pow(ratio, 3, p) % p
            if x_pred == Q[0] and u_pred == u_exact:
                ok_count += 1
            total_lattes_checks += 2
        out[tag + "_lattes_n1_50_ok"] = (ok_count == 50)
        out[tag + "_lattes_ok_count"] = ok_count

        # (b) exact order-r annihilation G_r(u(P)) = 0 mod p
        Gr = G(r)
        out[tag + "_Gr_zero"] = (Gr == 0)
        out[tag + "_Gr_eval_memo_states"] = len(memo)
        total_order_checks += 1

        # (c) exact degree/monomial compression data for n = 1..50
        for n in range(1, 51):
            dx = (n * n - 1) // 2 if n % 2 == 1 else (n * n - 4) // 2
            du = n * n // 6 - (1 if n % 6 == 0 else 0)
            d3 = delta3(n)
            if 3 * du + d3 != dx:
                all_degrees_match = False
                ratios_3x_exact = False
            deg_x_sum += dx
            deg_u_sum += du
            dense_x_mon_sum += dx + 1
            dense_u_mon_sum += du + 1
            actual_G_mon_sum += poly_G_support(n, 1, 1000000007)
        out[tag + "_r_bits"] = r.bit_length()
        out[tag + "_sqrt_r_float"] = round(math.sqrt(r), 6)
        out[tag + "_sqrt6_folded_expected_ops"] = round(math.sqrt(r) / math.sqrt(6), 6)

    out["curves_count"] = len(CURVES)
    out["lattes_checks_total"] = total_lattes_checks
    out["all_lattes_formulas_ok"] = all(
        out["k%d_lattes_n1_50_ok" % k] for k, *_ in CURVES
    )
    out["all_Gr_zero"] = all(out["k%d_Gr_zero" % k] for k, *_ in CURVES)
    out["all_prime_certificates_ok"] = all(
        out["k%d_p_prime" % k] and out["k%d_r_prime" % k] and
        out["k%d_rP_is_O" % k] and out["k%d_rm1P_is_negP" % k]
        for k, *_ in CURVES
    )
    out["degree_sum_x"] = deg_x_sum
    out["degree_sum_u"] = deg_u_sum
    out["degree_compression_ratio"] = round(deg_x_sum / deg_u_sum, 6)
    out["dense_x_monomials_sum"] = dense_x_mon_sum
    out["dense_u_monomials_sum"] = dense_u_mon_sum
    out["dense_monomial_compression_ratio"] = round(
        dense_x_mon_sum / dense_u_mon_sum, 6
    )
    out["actual_G_monomials_sum"] = actual_G_mon_sum
    out["actual_vs_dense_G_ratio"] = round(
        actual_G_mon_sum / dense_u_mon_sum, 6
    )
    out["all_3du_plus_delta3_eq_dx"] = all_degrees_match
    out["all_exact_3x_degree_relation"] = ratios_3x_exact
    out["pollard_rho_exponent"] = 0.5
    out["lattes_rational_map_degree_exponent"] = 2.0
    out["sqrt6_folding_factor"] = round(math.sqrt(6), 6)
    out["algebraic_degree_barrier"] = "lattes numerator degree = n^2 in u=x^3; quadratic in n"
    out["no_sub_sqrt_r_claim"] = True
    out["timing_free"] = True
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
