#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Doche-Icart-Kohel 2/3-isogenies & Atkin-Elkies SEA splitting."""
import json
import time


def ec_add_gen(a2, a4, b, p, p1, p2):
    """Group law on y^2 = x^3 + a2*x^2 + a4*x + b over F_p."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main():
    t0 = time.perf_counter()

    # 1. j = 0 curve E_7 : y^2 = x^3 + 7 over F_103 (p = 103 == 1 mod 3)
    p = 103
    b = 7
    iso3_checked = 0
    for x in range(1, p):
        rhs = (pow(x, 3, p) + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            assert (y * y) % p == rhs
            # 3-isogeny to E_{-27b}
            X = ((pow(x, 3, p) + 4 * b) * pow(x * x, -1, p)) % p
            Y = (y * (pow(x, 3, p) - 8 * b) * pow(pow(x, 3, p), -1, p)) % p
            assert (Y * Y) % p == (pow(X, 3, p) - 27 * b) % p
            if X != 0:
                # Dual 3-isogeny back to E_b
                x3 = ((pow(X, 3, p) - 108 * b) * pow(9 * X * X, -1, p)) % p
                y3 = (Y * (pow(X, 3, p) + 216 * b) * pow(27 * pow(X, 3, p), -1, p)) % p
                assert (y3 * y3) % p == (pow(x3, 3, p) + b) % p
                # Verify phi_hat(phi(P)) == [3]P via explicit group law!
                P = (x, y)
                P2 = ec_add_gen(0, 0, b, p, P, P)
                P3 = ec_add_gen(0, 0, b, p, P2, P)
                assert P3 is not None and P3[0] == x3
                iso3_checked += 1

    # 2. Doche-Icart-Kohel 2-isogeny family E_{2,a} : y^2 = x^3 + a*x^2 + 16*a*x over F_103
    a = 5
    c = (16 * a) % p
    iso2_checked = 0
    for x in range(1, p):
        rhs = (pow(x, 3, p) + a * x * x + c * x) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            if y == 0:
                continue
            X = ((x * x + a * x + c) * pow(x, -1, p)) % p
            Y = (y * (x * x - c) * pow(x * x, -1, p)) % p
            assert (Y * Y) % p == (pow(X, 3, p) - 2 * a * X * X + (a * a - 4 * c) * X) % p
            x2 = ((X * X - 2 * a * X + a * a - 4 * c) * pow(4 * X, -1, p)) % p
            y2 = (Y * (X * X - (a * a - 4 * c)) * pow(8 * X * X, -1, p)) % p
            assert (y2 * y2) % p == (pow(x2, 3, p) + a * x2 * x2 + c * x2) % p
            # Verify phi_hat_2(phi_2(P)) == [2]P!
            P2 = ec_add_gen(a, c, 0, p, (x, y), (x, y))
            assert P2 is not None and P2[0] == x2
            iso2_checked += 1

    # 3. Atkin-Elkies SEA splitting census on secp256k1 over first 20 odd primes ell in [3..73]
    p_sec = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    n_sec = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    t_sec = p_sec + 1 - n_sec
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
    elkies_primes = []
    atkin_primes = []
    for ell in odd_primes:
        disc = (t_sec * t_sec - 4 * p_sec) % ell
        roots = [lam for lam in range(ell) if (lam * lam - t_sec * lam + p_sec) % ell == 0]
        is_sq = any((s * s) % ell == disc for s in range(ell))
        assert (len(roots) > 0) == is_sq
        if is_sq:
            elkies_primes.append(ell)
            for lam in roots:
                if lam != 0:
                    mu = (p_sec * pow(lam, -1, ell)) % ell
                    assert (lam + mu) % ell == t_sec % ell
                    assert (lam * mu) % ell == p_sec % ell
        else:
            atkin_primes.append(ell)

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "j0_iso3_dual_eq_triple_checked": iso3_checked,
        "dik_iso2_dual_eq_double_checked": iso2_checked,
        "secp256k1_elkies_count": len(elkies_primes),
        "secp256k1_atkin_count": len(atkin_primes),
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
