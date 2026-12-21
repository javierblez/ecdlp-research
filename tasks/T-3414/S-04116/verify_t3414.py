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


def ser(Pt):
    return Pt[0].to_bytes(32, "big") + Pt[1].to_bytes(32, "big")


def H(label):
    return int.from_bytes(hashlib.sha256(label.encode()).digest(), "big")


def make_sig(tag):
    d = H(f"synthetic-key:{tag}") % (N - 1) + 1
    k = H(f"synthetic-nonce:{tag}") % (N - 1) + 1
    Q = ec_mul(d, G)
    R = ec_mul(k, G)
    c = int.from_bytes(hashlib.sha256(ser(R) + ser(Q) + tag.encode()).digest(), "big") % N
    s = (k + c * d) % N
    return Q, R, c, s


def batch_check(sigs, weights):
    a1, a2 = weights
    (Q1, R1, c1, s1), (Q2, R2, c2, s2) = sigs
    lhs = ec_mul((a1 * s1 + a2 * s2) % N, G)
    rhs = ec_add(ec_add(ec_mul(a1, R1), ec_mul(a2, R2)), ec_add(ec_mul(a1 * c1 % N, Q1), ec_mul(a2 * c2 % N, Q2)))
    return lhs == rhs


def main():
    assert (G[1] ** 2 - G[0] ** 3 - 7) % P == 0 and ec_mul(N, G) is None
    good = 0
    rejected = 0
    for i in range(25):
        sigs = [make_sig(f"b{i}-1"), make_sig(f"b{i}-2")]
        w = (H(f"w1:{i}") % (N - 1) + 1, H(f"w2:{i}") % (N - 1) + 1)
        assert batch_check(sigs, w)
        good += 1
        Q2, R2, c2, s2 = sigs[1]
        bad = [sigs[0], (Q2, R2, c2, (s2 + 1) % N)]
        assert not batch_check(bad, w)
        rejected += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "batches_verified": good, "tampered_rejected": rejected, "total": 25, "synthetic_keys_only": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
