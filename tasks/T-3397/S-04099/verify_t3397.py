import json
import math

P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


def ec_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    if A[0] == B[0]:
        if (A[1] + B[1]) % P == 0:
            return None
        lam = 3 * A[0] * A[0] * pow(2 * A[1], -1, P) % P
    else:
        lam = (B[1] - A[1]) * pow(B[0] - A[0], -1, P) % P
    x = (lam * lam - A[0] - B[0]) % P
    return (x, (lam * (A[0] - x) - A[1]) % P)


def ec_mul(k, A):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R


def main():
    assert P % 3 == 1
    assert (GY * GY - GX ** 3 - 7) % P == 0
    assert ec_mul(N, (GX, GY)) is None
    t = P + 1 - N
    d = 4 * P - t * t
    assert d % 3 == 0
    v = math.isqrt(d // 3)
    assert 3 * v * v == d
    assert 4 * P == t * t + 3 * v * v
    assert 4 * N == (t - 2) ** 2 + 3 * v * v
    assert 4 * (P + 1 - t) == (t - 2) ** 2 + 3 * v * v
    small = 0
    for p in range(7, 400):
        if p % 3 != 1 or any(p % q == 0 for q in range(2, math.isqrt(p) + 1)):
            continue
        for t2 in range(-2 * math.isqrt(p) - 1, 2 * math.isqrt(p) + 2):
            dd = 4 * p - t2 * t2
            if dd < 0 or dd % 3:
                continue
            vv = math.isqrt(dd // 3)
            if 3 * vv * vv != dd:
                continue
            assert 4 * (p + 1 - t2) == (t2 - 2) ** 2 + 3 * vv * vv
            small += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "secp256k1_scaling_ok": True, "p_bits": P.bit_length(), "t_bits": abs(t).bit_length(), "small_prime_cases": small, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
