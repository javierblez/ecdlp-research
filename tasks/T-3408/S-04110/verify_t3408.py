import hashlib
import json

P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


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


def H(label):
    return int.from_bytes(hashlib.sha256(label.encode()).digest(), "big")


def sign(d, z, k):
    r = ec_mul(k, G)[0] % N
    s = pow(k, -1, N) * (z + r * d) % N
    assert r and s
    return r, s


def main():
    assert (G[1] ** 2 - G[0] ** 3 - 7) % P == 0 and ec_mul(N, G) is None
    checked = 0
    for i in range(25):
        d = H(f"synthetic-key:{i}") % (N - 1) + 1
        k1 = H(f"synthetic-nonce-a:{i}") % (1 << 128) + 1
        k2 = H(f"synthetic-nonce-b:{i}") % (1 << 128) + 1
        z1 = H(f"synthetic-msg-a:{i}") % N
        z2 = H(f"synthetic-msg-b:{i}") % N
        r1, s1 = sign(d, z1, k1)
        r2, s2 = sign(d, z2, k2)
        num1 = s1 * k1 - z1 - r1 * d
        num2 = s2 * k2 - z2 - r2 * d
        assert num1 % N == 0 and num2 % N == 0
        m1 = num1 // N
        m2 = num2 // N
        assert s1 * k1 == z1 + r1 * d + m1 * N and s2 * k2 == z2 + r2 * d + m2 * N
        lhs = r2 * (s1 * k1 - z1) - r1 * (s2 * k2 - z2)
        assert lhs == (r2 * m1 - r1 * m2) * N
        assert (lhs % N) == 0
        assert (s1 * k1 - z1) % N == (r1 * d) % N
        checked += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "instances_checked": checked, "total": 25, "nonce_bits": 128, "synthetic_keys_only": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
