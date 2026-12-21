import json

p = 1009
B = 4


def ec_add(A, C):
    if A is None:
        return C
    if C is None:
        return A
    if A[0] == C[0]:
        if (A[1] + C[1]) % p == 0:
            return None
        lam = 3 * A[0] * A[0] * pow(2 * A[1], -1, p) % p
    else:
        lam = (C[1] - A[1]) * pow(C[0] - A[0], -1, p) % p
    x = (lam * lam - A[0] - C[0]) % p
    return (x, (lam * (A[0] - x) - A[1]) % p)


def mul(k, A):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R


def psi3(x):
    return (3 * x ** 4 + 12 * B * x) % p


def main():
    assert p % 3 == 1
    pts = [(x, y) for x in range(p) for y in range(p) if (y * y - x ** 3 - B) % p == 0]
    assert pts
    n_total = len(pts) + 1
    torsion3 = 0
    for (x, y) in pts:
        factored = 3 * x * (x ** 3 + 4 * B) % p
        assert psi3(x) == factored
        is_3 = mul(3, (x, y)) is None
        assert (psi3(x) == 0) == is_3
        torsion3 += is_3
    assert torsion3 + 1 == 3 or torsion3 + 1 == 9 or torsion3 + 1 == 1
    for x in range(p):
        assert psi3(x) == 3 * x * (x ** 3 + 4 * B) % p
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "field": p, "b": B, "affine_points_checked": len(pts), "group_order": n_total, "three_torsion_nonzero": torsion3, "iff_holds_for_all_points": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
