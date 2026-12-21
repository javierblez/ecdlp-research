import hashlib
import json

p = 1009


def ec_add(A, B, a=0):
    if A is None:
        return B
    if B is None:
        return A
    if A[0] == B[0]:
        if (A[1] + B[1]) % p == 0:
            return None
        lam = (3 * A[0] * A[0] + a) * pow(2 * A[1], -1, p) % p
    else:
        lam = (B[1] - A[1]) * pow(B[0] - A[0], -1, p) % p
    x = (lam * lam - A[0] - B[0]) % p
    return (x, (lam * (A[0] - x) - A[1]) % p)


def mul(k, A):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R


def H(label):
    return int.from_bytes(hashlib.sha256(label.encode()).digest()[:4], "big")


def main():
    assert p % 3 == 1
    identity_checked = 0
    for i in range(25):
        x = H(f"x:{i}") % p
        b = H(f"b:{i}") % (p - 1) + 1
        assert (3 * x * x * (x ** 3 + 4 * b) - 3 * x ** 5 - 12 * b * x * x) % p == 0
        identity_checked += 1
    flexes = 0
    curves = 0
    for b in range(1, 40):
        pts = []
        for x in range(p):
            if (x * (x ** 3 + 4 * b)) % p == 0:
                rhs = (x ** 3 + b) % p
                for y in range(p):
                    if y * y % p == rhs:
                        pts.append((x, y))
        for Pt in pts:
            assert mul(3, Pt) is None
            flexes += 1
        if pts:
            curves += 1
    assert flexes > 0 and curves > 0
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "identity_instances": identity_checked, "field": p, "curves_with_flexes_checked": curves, "three_torsion_points_verified": flexes, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
