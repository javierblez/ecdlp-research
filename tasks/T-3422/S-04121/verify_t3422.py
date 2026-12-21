import hashlib
import json

p = 2 ** 255 - 19
A = 486662
A24 = (A + 2) * pow(4, -1, p) % p
assert A24 == 121666


def sqrt_mod(a):
    a %= p
    r = pow(a, (p + 3) // 8, p)
    if r * r % p != a:
        r = r * pow(2, (p - 1) // 4, p) % p
    return r if r * r % p == a else None


def xdbl(X, Z):
    s = (X + Z) ** 2 % p
    d = (X - Z) ** 2 % p
    t = (s - d) % p
    assert t == 4 * X * Z % p
    return s * d % p, t * ((d + A24 * t) % p) % p


def affine_double_x(u, v):
    lam = (3 * u * u + 2 * A * u + 1) * pow(2 * v, -1, p) % p
    return (lam * lam - A - 2 * u) % p


def main():
    checked = 0
    i = 0
    while checked < 25:
        i += 1
        u = int.from_bytes(hashlib.sha256(f"u:{i}".encode()).digest(), "big") % p
        rhs = (u ** 3 + A * u * u + u) % p
        v = sqrt_mod(rhs)
        if v is None or v == 0 or u == 0:
            continue
        assert (v * v - rhs) % p == 0
        z = int.from_bytes(hashlib.sha256(f"z:{i}".encode()).digest(), "big") % (p - 1) + 1
        X, Z = u * z % p, z
        X2, Z2 = xdbl(X, Z)
        assert Z2 != 0
        assert X2 * pow(Z2, -1, p) % p == affine_double_x(u, v)
        x_plus = (X + Z) ** 2 - (X - Z) ** 2
        assert (x_plus - 4 * X * Z) % p == 0
        checked += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "points_checked": checked, "p_bits": p.bit_length(), "A": A, "a24": A24, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
