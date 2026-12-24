#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8228 (ECDLP.R392J0.H3):
Verifies BLS24 Phi_24(p) divisibility, easy-part factorization, p^12-Frobenius
inversion, and minimal embedding degree k = 24 across 5 concrete BLS24 prime
curves (BLS24-315 z = -3218079743 plus z in {46, 49, -68, -110}):
  1. 20-base Miller-Rabin primality of p(z) and r(z);
  2. Exact H3: r | (p^8 - p^4 + 1), p^24 - 1 == (p^12 - 1)*(p^4 + 1)*(p^8 - p^4 + 1),
     and p^12 + 1 == (p^4 + 1)*(p^8 - p^4 + 1);
  3. Minimal embedding degree k = 24: p^24 == 1 (mod r), p^12 == -1 (mod r)
     (exact p^12-Frobenius inversion on G_{Phi_24}), and p^d != 1 (mod r) for all
     7 proper divisors d in {1, 2, 3, 4, 6, 8, 12} of 24;
  4. Live curve verification on E_b: y^2 = x^3 + b (unreduced [r]Q = O and
     [r - 1]Q = -Q for Q = [h1]P != O) across all 5 BLS24 prime curves.
"""

import json

SEEDS = [-(1 << 32) + (1 << 30) + (1 << 21) + (1 << 20) + 1, 46, 49, -68, -110]
PROPER_DIVISORS_24 = (1, 2, 3, 4, 6, 8, 12)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r0 = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r0 = i, (b * b) % p, (t * b * b) % p, (r0 * b) % p
    return r0


def ec_add(P1, P2, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def find_curve_and_order_r_point(p: int, h1: int, r: int):
    for b in range(1, 50):
        for x in range(1, 50):
            y = sqrt_mod(x * x * x + b, p)
            if y is None or y == 0:
                continue
            P = (x, y)
            Q = ec_mul_unreduced(h1, P, p)
            if Q is not None and ec_mul_unreduced(r, Q, p) is None:
                negQ = (Q[0], (-Q[1]) % p)
                if ec_mul_unreduced(r - 1, Q, p) == negQ:
                    return b, Q
    raise RuntimeError("No BLS24 curve found")


def main():
    violations = 0
    primes_ok = 0
    phi24_div_ok = 0
    easy_part_ok = 0
    p12_plus1_ok = 0
    frob12_inv_ok = 0
    minimal_k24_ok = 0
    ec_order_r_ok = 0
    p_bits_list = []
    r_bits_list = []
    b_list = []

    for z in SEEDS:
        r = z**8 - z**4 + 1
        P243 = (z - 1) ** 2 * r + 3 * z
        assert z % 3 == 1 and P243 % 3 == 0
        p = P243 // 3
        h1 = (z - 1) ** 2 // 3
        assert p == z + h1 * r

        if is_probable_prime(p) and is_probable_prime(r):
            primes_ok += 1
        else:
            violations += 1

        phi24 = p**8 - p**4 + 1
        if phi24 % r == 0:
            phi24_div_ok += 1
        else:
            violations += 1

        if p**24 - 1 == (p**12 - 1) * (p**4 + 1) * phi24:
            easy_part_ok += 1
        else:
            violations += 1

        if p**12 + 1 == (p**4 + 1) * phi24:
            p12_plus1_ok += 1
        else:
            violations += 1

        if pow(p, 12, r) == r - 1:
            frob12_inv_ok += 1
        else:
            violations += 1

        if pow(p, 24, r) == 1 and all(pow(p, d, r) != 1 for d in PROPER_DIVISORS_24):
            minimal_k24_ok += 1
        else:
            violations += 1

        b, Q = find_curve_and_order_r_point(p, h1, r)
        b_list.append(b)
        p_bits_list.append(p.bit_length())
        r_bits_list.append(r.bit_length())
        if Q is not None:
            ec_order_r_ok += 1
        else:
            violations += 1

    result = {
        "curve_b_values": ",".join(map(str, b_list)),
        "curves_tested": len(SEEDS),
        "easy_part_factorization_ok": easy_part_ok,
        "ec_order_r_ok": ec_order_r_ok,
        "frob12_inversion_ok": frob12_inv_ok,
        "minimal_k24_ok": minimal_k24_ok,
        "p12_plus1_factorization_ok": p12_plus1_ok,
        "p_bits_list": ",".join(map(str, p_bits_list)),
        "phi24_divisibility_ok": phi24_div_ok,
        "primes_ok": primes_ok,
        "r_bits_list": ",".join(map(str, r_bits_list)),
        "seeds": ",".join(map(str, SEEDS)),
        "task_id": "T-8228",
        "theorem": "ECDLP.R392J0.H3",
        "violations": violations,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
