"""Synthetic secp256k1 group-arithmetic checks for two additive tweak identities."""

import json

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    55066263022277343669578718895168534326250603453777594175500187360389116729240,
    32670510020758816978083085130507043184471273380659243275938904335757337482424,
)


def on_curve(point):
    if point is None:
        return True
    x, y = point
    return 0 <= x < P and 0 <= y < P and (y * y - x * x * x - 7) % P == 0


def neg(point):
    return None if point is None else (point[0], (-point[1]) % P)


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if x1 == x2:
        numerator = 3 * x1 * x1
        denominator = 2 * y1
    else:
        numerator = y2 - y1
        denominator = x2 - x1
    slope = numerator * pow(denominator % P, -1, P) % P
    x3 = (slope * slope - x1 - x2) % P
    y3 = (slope * (x1 - x3) - y1) % P
    out = (x3, y3)
    assert on_curve(out)
    return out


def mul(scalar, point):
    scalar %= N
    out = None
    while scalar:
        if scalar & 1:
            out = add(out, point)
        point = add(point, point)
        scalar >>= 1
    return out


def main():
    assert on_curve(G)
    assert mul(N, G) is None
    # Fixed synthetic scalars; no wallet, account, or externally supplied key is used.
    vectors = (
        (0, 0, 0),
        (1, 2, 3),
        (0x123456789ABCDEF, 0x13579BDF2468ACE, 0xDEADBEEF),
        (N - 17, N - 29, 71),
    )
    for sk, t1, t2 in vectors:
        public = mul(sk, G)
        tweak1 = mul(t1, G)
        tweak2 = mul(t2, G)
        path_left = mul(sk + t1 + t2, G)
        path_right = add(public, add(tweak1, tweak2))
        assert path_left == path_right
        tweak = (t1 + t2) % N
        tweaked = add(public, mul(tweak, G))
        sk_prime = (sk + tweak) % N
        assert tweaked == mul(sk_prime, G)
        assert add(tweaked, neg(mul(tweak, G))) == public
        assert (sk_prime - tweak) % N == sk % N
    result = {
        "ok": True,
        "vectors": len(vectors),
        "curve": "secp256k1",
        "path_associativity": True,
        "tweak_forward": True,
        "tweak_reverse": True,
        "synthetic_only": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
