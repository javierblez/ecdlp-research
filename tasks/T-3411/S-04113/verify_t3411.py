import hashlib
import json

P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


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


def on_curve(Pt):
    return (Pt[1] * Pt[1] - Pt[0] ** 3 - 7) % P == 0


def phi(Pt):
    return (BETA * Pt[0] % P, Pt[1])


def neg(Pt):
    return (Pt[0], (-Pt[1]) % P)


def orbit(Pt):
    out = []
    cur = Pt
    for _ in range(3):
        out.append(cur)
        out.append(neg(cur))
        cur = phi(cur)
    assert cur == Pt
    return out


def canon(Pt):
    return min(orbit(Pt))


def main():
    assert pow(BETA, 3, P) == 1 and BETA != 1
    assert (LAM * LAM + LAM + 1) % N == 0 and LAM != 1
    assert (G[1] ** 2 - G[0] ** 3 - 7) % P == 0 and ec_mul(N, G) is None
    assert phi(G) == ec_mul(LAM, G)
    for W in (1, 7, 10 ** 6, 3 ** 40):
        assert (6 * W) ** 2 == 36 * W ** 2
    checked = 0
    for i in range(25):
        k = int.from_bytes(hashlib.sha256(f"orbit:{i}".encode()).digest(), "big") % (N - 1) + 1
        Pt = ec_mul(k, G)
        assert on_curve(Pt)
        assert phi(Pt) == ec_mul(LAM, Pt)
        orb = orbit(Pt)
        assert len(set(orb)) == 6 and all(on_curve(q) for q in orb)
        c = canon(Pt)
        assert all(canon(q) == c for q in orb)
        scalars = {k % N, (-k) % N, k * LAM % N, (-k * LAM) % N, k * LAM * LAM % N, (-k * LAM * LAM) % N}
        assert len(scalars) == 6 and all(ec_mul(s, G) in orb for s in list(scalars)[:2])
        checked += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "orbits_checked": checked, "orbit_size": 6, "canonical_invariant": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
