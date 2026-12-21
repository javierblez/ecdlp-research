"""Pure-Python stdlib verifier for T-3562: j=0 discriminant formula."""

import json
import sys
import time

# (name, p, a, b, Gx, Gy, n)
CURVES = [
    (
        "secp256k1",
        2**256 - 2**32 - 977,
        0,
        7,
        55066263022277343669578718895168534326250603453777594175500187360389116729240,
        32670510020758816978083085130507043184471273380659243275938904335757337482424,
        0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    ),
    (
        "BN254",
        21888242871839275222246405745257275088696311157297823662689037894645226208583,
        0,
        3,
        1,
        2,
        21888242871839275222246405745257275088548364400416034343698204186575808495617,
    ),
    (
        "BLS12-381",
        4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787,
        0,
        4,
        0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
        0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1,
        0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001,
    ),
]


def disc_sw(a, b):
    return -16 * (4 * a**3 + 27 * b**2)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R


def main():
    t0 = time.perf_counter()
    # Exact integer identity checks.
    for b in (-17, -1, 0, 1, 7, 49, 2**128 + 3):
        assert disc_sw(0, b) == -432 * b**2
    checks = []
    for name, p, a, b, Gx, Gy, n in CURVES:
        assert a == 0
        d_mod = disc_sw(a, b) % p
        assert d_mod == (-432 * b * b) % p
        assert d_mod != 0
        G = (Gx, Gy)
        assert (Gy * Gy - (Gx**3 + a * Gx + b)) % p == 0
        assert ec_mul(n, G, a, p) is None
        checks.append({
            "curve": name,
            "p_bits": p.bit_length(),
            "b": b,
            "disc_mod_p": str(d_mod),
            "formula_matches": True,
            "nonsingular": True,
            "generator_on_curve": True,
            "n_times_G_is_infinity": True,
        })
    result = {
        "ok": True,
        "task": "T-3562",
        "theorem": "j0_discriminant_formula",
        "identity_checked": "disc_sw 0 b = -432 * b^2",
        "integer_checks": 7,
        "curves": checks,
        "all_ok": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))
    print("elapsed_s", round(time.perf_counter() - t0, 3), file=sys.stderr)


if __name__ == "__main__":
    main()
