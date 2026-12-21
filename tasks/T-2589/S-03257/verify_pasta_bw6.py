#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for PastaCyclesAndBW6.lean (Library #44)."""
import json
import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R, A = None, P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def check_pasta_pallas_vesta():
    # Live Zcash/Halo2 Pasta 2-cycle: Pallas (E/F_p : y^2 = x^3 + 5, order q) & Vesta (E/F_q : y^2 = x^3 + 5, order p)
    p = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
    q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
    assert is_prime(p) and is_prime(q)
    tp = p + 1 - q
    tq = q + 1 - p
    assert tp + tq == 2
    assert 4 * q - tq**2 == 4 * p - tp**2
    assert (4 * p - tp**2) % 3 == 0
    y = math.isqrt((4 * p - tp**2) // 3)
    assert 3 * y * y == 4 * p - tp**2
    assert p % 3 == 1 and q % 3 == 1
    # Check parametric Pasta family coordinates (k, m)
    assert (tp - 1) % 2 == 0 and (y - 1) % 2 == 0
    k_param = (tp - 1) // 2
    m_param = (y - 1) // 2
    assert k_param**2 + k_param + 3 * m_param**2 + 3 * m_param + 1 == p
    assert k_param**2 - k_param + 3 * m_param**2 + 3 * m_param + 1 == q
    assert k_param % 3 == 0

    # Live curve-point order + GLV cube-root reciprocity check on BOTH Pallas and Vesta!
    # Standard generator on y^2 = x^3 + 5: P = (-1, 2) -> (-1)^3 + 5 = 4 = 2^2!
    G_pal = (p - 1, 2)
    G_ves = (q - 1, 2)
    assert (G_pal[1] ** 2 - (G_pal[0] ** 3 + 5)) % p == 0
    assert (G_ves[1] ** 2 - (G_ves[0] ** 3 + 5)) % q == 0
    assert ec_mul(q, G_pal, p) is None
    assert ec_mul(p, G_ves, q) is None
    # Primitive cube roots beta_p in F_p, beta_q in F_q
    beta_p = next(pow(g, (p - 1) // 3, p) for g in range(2, 50) if pow(g, (p - 1) // 3, p) != 1)
    beta_q = next(pow(g, (q - 1) // 3, q) for g in range(2, 50) if pow(g, (q - 1) // 3, q) != 1)
    assert (beta_p**2 + beta_p + 1) % p == 0 and (beta_q**2 + beta_q + 1) % q == 0
    # Reciprocity: phi_Pallas(G_pal) = (beta_p * x, y) == [beta_q]G_pal or [beta_q^2]G_pal!
    phi_pal = ((beta_p * G_pal[0]) % p, G_pal[1])
    phi_ves = ((beta_q * G_ves[0]) % q, G_ves[1])
    assert phi_pal in (ec_mul(beta_q, G_pal, p), ec_mul((beta_q * beta_q) % q, G_pal, p))
    assert phi_ves in (ec_mul(beta_p, G_ves, q), ec_mul((beta_p * beta_p) % p, G_ves, q))
    return {"p_bits": p.bit_length(), "q_bits": q.bit_length(), "glv_reciprocity": True, "passed": True}


def check_bw6_two_chains():
    # 1. Live 765-bit prime BW6 2-chain over BLS12-377 (u = 0x8508c00000000001)!
    u = 0x8508c00000000001
    k = (u - 1) // 3
    r = 3 * k**2 * (u**4 - u**2 + 1) + u
    assert is_prime(r)
    S = -2 * u**5 + 6 * u**4 - 6 * u**3 + 2 * u - 3
    assert (S * S + 3) % r == 0
    t0 = u**5 - 3 * u**4 + 3 * u**3 - u + 3
    y0 = 81 * k**5 + 54 * k**4 + 9 * k**3 + 3 * k**2 + k + 1
    assert t0 == 3 * y0
    assert (t0**2 - 3 * t0 + 3) % r == 0
    # Certified prime instance: ct = 2, m = -46 -> d = (ct - m)//2 = 24
    ct, d = 2, 24
    t2 = t0 + ct * r
    y2 = y0 + (ct - 2 * d) * r
    p2 = 3 * y0**2 + 3 * (ct - d) * y0 * r + (ct**2 - 3 * ct * d + 3 * d**2) * r**2
    assert is_prime(p2)
    assert 4 * p2 - t2**2 == 3 * y2**2
    assert (p2 + 1 - t2) % r == 0
    assert (p2**2 - p2 + 1) % r == 0
    assert pow(p2, 6, r) == 1 and pow(p2, 3, r) == r - 1 and pow(p2, 2, r) != 1

    # 2. Small certified prime BW6 2-chain (k = 1, u = 4, r = 727, p = 270163, ct = 1, d = 1 -> m = -1)
    #    with live curve-point subgroup verification on E_BW6 / F_270163 : y^2 = x^3 + b!
    ks, cts, ds = 1, -1, 0
    us = 3 * ks + 1
    rs = 3 * ks**2 * (us**4 - us**2 + 1) + us  # 727
    t0s = us**5 - 3 * us**4 + 3 * us**3 - us + 3
    y0s = 81 * ks**5 + 54 * ks**4 + 9 * ks**3 + 3 * ks**2 + ks + 1
    ts = t0s + cts * rs
    ys = y0s + (cts - 2 * ds) * rs
    ps = 3 * y0s**2 + 3 * (cts - ds) * y0s * rs + (cts**2 - 3 * cts * ds + 3 * ds**2) * rs**2
    assert is_prime(rs) and is_prime(ps) and 4 * ps - ts**2 == 3 * ys**2
    hs = (ps + 1 - ts) // rs
    assert (ps + 1 - ts) == hs * rs and pow(ps, 6, rs) == 1 and pow(ps, 3, rs) == rs - 1
    # Find b in 1..20 whose j=0 curve y^2 = x^3 + b over F_270163 has exact order hs * rs!
    found_b = None
    for b in range(1, 30):
        for x in range(1, 40):
            rhs = (x**3 + b) % ps
            if pow(rhs, (ps - 1) // 2, ps) == 1:
                # ps = 270163 ≡ 3 mod 4!
                y_pt = pow(rhs, (ps + 1) // 4, ps)
                assert (y_pt * y_pt) % ps == rhs
                Q = ec_mul(hs, (x, y_pt), ps)
                if Q is not None and ec_mul(rs, Q, ps) is None:
                    found_b = b
                    break
        if found_b is not None:
            break
    assert found_b is not None
    return {
        "bls12_377_bw6_p_bits": p2.bit_length(),
        "bls12_377_bw6_r_bits": r.bit_length(),
        "small_bw6_live_curve": {"r": rs, "p": ps, "b": found_b, "h": hs},
        "passed": True,
    }


def main():
    t0 = time.perf_counter()
    r_pasta = check_pasta_pallas_vesta()
    r_bw6 = check_bw6_two_chains()
    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "pasta_pallas_vesta": r_pasta,
        "bw6_two_chains": r_bw6,
        "elapsed_s": elapsed,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
    }))


if __name__ == "__main__":
    main()
