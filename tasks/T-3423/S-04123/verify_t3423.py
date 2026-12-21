import hashlib
import json

p = 2 ** 255 - 19
A = 486662


def sqrt_mod(a):
    a %= p
    r = pow(a, (p + 3) // 8, p)
    if r * r % p != a:
        r = r * pow(2, (p - 1) // 4, p) % p
    return r if r * r % p == a else None


def point(tag):
    i = 0
    while True:
        i += 1
        u = int.from_bytes(hashlib.sha256(f"{tag}:{i}".encode()).digest(), "big") % p
        rhs = (u ** 3 + A * u * u + u) % p
        v = sqrt_mod(rhs)
        if v is not None and v != 0 and u != 0:
            return u, v


def add(P1, P2):
    u1, v1 = P1
    u2, v2 = P2
    assert u1 != u2
    lam = (v2 - v1) * pow(u2 - u1, -1, p) % p
    u3 = (lam * lam - A - u1 - u2) % p
    return u3, (lam * (u1 - u3) - v1) % p


def xadd(X1, Z1, X2, Z2, Xd, Zd):
    a = (X1 - Z1) * (X2 + Z2) % p
    b = (X1 + Z1) * (X2 - Z2) % p
    assert (a + b - 2 * (X1 * X2 - Z1 * Z2)) % p == 0
    return Zd * (a + b) ** 2 % p, Xd * (a - b) ** 2 % p


def main():
    checked = 0
    for i in range(25):
        P1 = point(f"p1:{i}")
        P2 = point(f"p2:{i}")
        if P1[0] == P2[0]:
            continue
        S = add(P1, P2)
        D = add(P1, (P2[0], (-P2[1]) % p))
        z1, z2, zd = (int.from_bytes(hashlib.sha256(f"z{j}:{i}".encode()).digest(), "big") % (p - 1) + 1 for j in (1, 2, 3))
        X3, Z3 = xadd(P1[0] * z1 % p, z1, P2[0] * z2 % p, z2, D[0] * zd % p, zd)
        assert Z3 != 0
        assert X3 * pow(Z3, -1, p) % p == S[0]
        checked += 1
    assert checked == 25
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "pairs_checked": checked, "p_bits": p.bit_length(), "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
