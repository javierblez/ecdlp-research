import hashlib
import json
import math

P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


def emul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u - y * v)


def trace(z):
    return 2 * z[0] - z[1]


def norm(z):
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def check_char(z):
    t = trace(z)
    n = norm(z)
    lhs = emul(z, z)
    rhs = (t * z[0] - n, t * z[1])
    return lhs == rhs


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
    assert d > 0 and d % 3 == 0
    v = math.isqrt(d // 3)
    assert 3 * v * v == d
    assert (t + v) % 2 == 0
    y = v
    x = (t + y) // 2
    pi = (x, y)
    assert trace(pi) == t and norm(pi) == P
    assert check_char(pi)
    assert emul(pi, pi) == (t * x - P, t * y)
    one = (1, 0)
    pm1 = (x - 1, y)
    assert norm(pm1) == N == P + 1 - t
    for i in range(25):
        h = hashlib.sha256(f"eis:{i}".encode()).digest()
        z = (int.from_bytes(h[:16], "big") - 2 ** 127, int.from_bytes(h[16:], "big") - 2 ** 127)
        assert check_char(z)
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "secp256k1_char_ok": True, "norm_pi_minus_1_equals_order": True, "random_eisenstein_checked": 25, "p_bits": P.bit_length(), "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
