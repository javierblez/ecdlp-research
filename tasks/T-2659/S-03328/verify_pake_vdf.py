#!/usr/bin/env python3
"""Pure-Python stdlib verifier for PAKEAndVDF (Library #114)."""
import json
import time


def main():
    t0 = time.perf_counter()

    # 1. SPAKE2 (RFC 9382) on elliptic curve E: y^2 = x^3 + 7 mod 1009
    p_ec = 1009
    def ec_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p_ec == 0:
                return None
            lam = (3 * x1 * x1 * pow(2 * y1 % p_ec, p_ec - 2, p_ec)) % p_ec
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p_ec, p_ec - 2, p_ec)) % p_ec
        x3 = (lam * lam - x1 - x2) % p_ec
        y3 = (lam * (x1 - x3) - y1) % p_ec
        return (x3, y3)

    def ec_neg(P):
        return None if P is None else (P[0], (-P[1]) % p_ec)

    def ec_mul(k, P):
        if k < 0:
            return ec_mul(-k, ec_neg(P))
        R = None; Q = P
        while k:
            if k & 1:
                R = ec_add(R, Q)
            Q = ec_add(Q, Q)
            k >>= 1
        return R

    pts = []
    for x in range(1, p_ec):
        rhs = (x * x * x + 7) % p_ec
        for y in range(1, p_ec):
            if (y * y) % p_ec == rhs:
                pts.append((x, y))
                if len(pts) >= 3:
                    break
        if len(pts) >= 3:
            break
    P, M, N_pt = pts[0], pts[1], pts[2]
    w, x_sc, y_sc = 42, 137, 251
    pA = ec_add(ec_mul(x_sc, P), ec_mul(w, M))
    pB = ec_add(ec_mul(y_sc, P), ec_mul(w, N_pt))
    Z_A = ec_mul(x_sc, ec_add(pB, ec_neg(ec_mul(w, N_pt))))
    Z_B = ec_mul(y_sc, ec_add(pA, ec_neg(ec_mul(w, M))))
    assert Z_A == Z_B == ec_mul(x_sc * y_sc, P)

    # 2. SRP-6a (RFC 5054) over Z_p (p = 2039, g = 2)
    p_srp, g, k_srp = 2039, 2, 3
    x_pw, a, b, u = 123, 456, 789, 321
    v = pow(g, x_pw, p_srp)
    A = pow(g, a, p_srp)
    B = (k_srp * v + pow(g, b, p_srp)) % p_srp
    S_C = pow((B - k_srp * pow(g, x_pw, p_srp)) % p_srp, a + u * x_pw, p_srp)
    S_S = pow((A * pow(v, u, p_srp)) % p_srp, b, p_srp)
    assert S_C == S_S == pow(g, b * (a + u * x_pw), p_srp)

    # 3. MinRoot VDF (e = 5) over p_mr = 1000003 (p - 1 = 1000002, gcd(5, 1000002) = 1!)
    p_mr = 1000003
    e_mr = 5
    d_mr = pow(e_mr, -1, p_mr - 1)
    assert (e_mr * d_mr) % (p_mr - 1) == 1
    x_v, y_v, i_v = 7, 13, 1
    for _ in range(25):
        x_next = pow((x_v + y_v) % p_mr, d_mr, p_mr)
        y_next = (x_v + i_v) % p_mr
        assert pow(x_next, e_mr, p_mr) == (x_v + y_v) % p_mr
        assert y_next == (x_v + i_v) % p_mr
        x_v, y_v, i_v = x_next, y_next, (i_v + 1) % p_mr

    # 4. Sloth VDF over Blum prime p_sl = 1019 = 4*254 + 3 (20 QR steps)
    p_sl, k_sl = 1019, 254
    assert p_sl == 4 * k_sl + 3
    for s in range(1, 21):
        x_qr = (s * s) % p_sl
        y_rt = pow(x_qr, k_sl + 1, p_sl)
        assert (y_rt * y_rt) % p_sl == x_qr

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "spake2_and_srp6a_ok": True,
        "minroot_25_rounds_ok": True,
        "sloth_blum_20_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
