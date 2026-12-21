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
    recovered = 0
    for i in range(25):
        d = H(f"synthetic-key:{i}") % (N - 1) + 1
        k1 = H(f"synthetic-nonce:{i}") % (N - 1) + 1
        a = H(f"synthetic-a:{i}") % (N - 2) + 2
        b = H(f"synthetic-b:{i}") % N
        k2 = (a * k1 + b) % N
        assert k2 != 0
        z1 = H(f"synthetic-msg-a:{i}") % N
        z2 = H(f"synthetic-msg-b:{i}") % N
        r1, s1 = sign(d, z1, k1)
        r2, s2 = sign(d, z2, k2)
        assert r1 != r2
        lhs_coeff = (r2 * s1 - a * r1 * s2) % N
        rhs = (r2 * z1 - r1 * z2 + r1 * s2 * b) % N
        assert lhs_coeff != 0
        assert lhs_coeff * k1 % N == rhs
        k1_rec = rhs * pow(lhs_coeff, -1, N) % N
        d_rec = (s1 * k1_rec - z1) * pow(r1, -1, N) % N
        assert k1_rec == k1 and d_rec == d
        assert (s2 * (a * k1_rec + b) - z2 - r2 * d_rec) % N == 0
        recovered += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "recovered": recovered, "total": 25, "synthetic_keys_only": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
