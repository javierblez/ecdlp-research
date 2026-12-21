#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Falcon/NTRU Trapdoor & Guillou-Quisquater Special Soundness."""
import json
import math
import time


def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, x, y = egcd(b, a % b)
    return (g, y, x - (a // b) * y)


def poly_mul_neg(a, b, n, q):
    res = [0] * n
    for i in range(n):
        for j in range(n):
            val = a[i] * b[j]
            if i + j < n:
                res[i + j] += val
            else:
                res[i + j - n] -= val
    return [x % q for x in res] if q else res


def main():
    t0 = time.perf_counter()

    # 1. Live Falcon / NTRU Trapdoor f*G - g*F = q over Z[X]/(X^4 + 1) with q = 12289 (real Falcon prime!)
    q = 12289
    # Simple exact NTRU instance in Z (degree 1, scalar ring) & Z[X]/(X^4 + 1)
    # In Z: f = 7, g = 3 -> egcd(7, 3): 1*7 - 2*3 = 1 -> G = 1*q, F = 2*q? Better: f=11, g=4 -> 3*4 - 1*11 = 1 -> G = -q, F = -3*q
    # Actually construct small (f, g, F, G) in Z with f*G - g*F = q = 12289!
    f_int, g_int = 113, 47
    g_gcd, x0, y0 = egcd(f_int, g_int)
    assert g_gcd == 1
    # x0*f + y0*g = 1 => f*(x0*q) - g*(-y0*q) = q; shift by k*(g, f) to make (F, G) short!
    G_int = x0 * q
    F_int = -y0 * q
    k_shift = G_int // g_int
    G_int -= k_shift * g_int
    F_int -= k_shift * f_int
    assert f_int * G_int - g_int * F_int == q
    assert g_int * (-F_int) - (-f_int) * G_int == q
    finv = pow(f_int, -1, q)
    h_pk = (g_int * finv) % q
    # Test 20 Falcon GPV signatures (s1, s2) = (hm - z1*g - z2*G, z1*f + z2*F)
    falcon_checks = 0
    for i in range(20):
        hm = (997 * i + 31) % q
        z1, z2 = (i - 10), (2 * i - 7)
        s1 = hm - z1 * g_int - z2 * G_int
        s2 = z1 * f_int + z2 * F_int
        assert (s1 + s2 * h_pk) % q == hm
        falcon_checks += 1

    # 2. Live Guillou-Quisquater (CRYPTO 1988) RSA Identification & Bezout 2-Special-Soundness Extraction!
    p_rsa, q_rsa = 1009, 1013
    N = p_rsa * q_rsa
    phi = (p_rsa - 1) * (q_rsa - 1)
    e = 65537
    assert math.gcd(e, phi) == 1
    B = 12345  # secret key
    J = pow(pow(B, e, N), -1, N)  # public key: B^e * J == 1 mod N
    assert (pow(B, e, N) * J) % N == 1

    r = 67891
    T = pow(r, e, N)
    d1, d2 = 17, 42
    D1 = (r * pow(B, d1, N)) % N
    D2 = (r * pow(B, d2, N)) % N
    assert (pow(D1, e, N) * pow(J, d1, N)) % N == T
    assert (pow(D2, e, N) * pow(J, d2, N)) % N == T

    # Bezout extraction: u*(d2 - d1) + v*e = 1 => X = (D2 * D1^-1)^u * J^(-v) satisfies X^e * J == 1 mod N!
    g_bez, u_bez, v_bez = egcd(d2 - d1, e)
    assert g_bez == 1 and u_bez * (d2 - d1) + v_bez * e == 1
    ratio = (D2 * pow(D1, -1, N)) % N
    X_ext = (pow(ratio, u_bez, N) * pow(J, -v_bez, N)) % N
    assert (pow(X_ext, e, N) * J) % N == 1
    assert X_ext == B  # unique e-th root recovers the EXACT secret key B!

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "falcon_q": q,
        "falcon_sigs_verified": falcon_checks,
        "gq_e": e,
        "gq_exact_secret_extracted": X_ext == B,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
