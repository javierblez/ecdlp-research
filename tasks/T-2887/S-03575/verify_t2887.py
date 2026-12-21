#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2887: GLV Babai decomposition on secp256k1."""
import json
import math
import random
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        s = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        s = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (s * s - x1 - x2) % P
    y3 = (s * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k, Pt):
    if k < 0:
        k = -k
        Pt = (Pt[0], (-Pt[1]) % P)
    res = None
    cur = Pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def glv_short_basis(r, lam):
    """Exact GLV (2001) Euclidean short basis (v1, v2) with det == +r."""
    lim = math.isqrt(r)
    r0, r1 = r, lam
    t0, t1 = 0, 1
    seq = [(r0, t0), (r1, t1)]
    while r1 >= lim:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
        seq.append((r1, t1))
    # Last index m where r_m >= lim is len(seq) - 2
    m = len(seq) - 2
    v1 = (seq[m + 1][0], -seq[m + 1][1])
    # Compute one more Euclidean step for candidate m + 2
    q = seq[m][0] // seq[m + 1][0]
    c_a = (seq[m][0], -seq[m][1])
    c_b = (seq[m][0] - q * seq[m + 1][0], -(seq[m][1] - q * seq[m + 1][1]))
    # Note: c_b is actually seq[m+2] if we hadn't stopped; verify both have det = +-r
    if c_a[0] * c_a[0] + c_a[1] * c_a[1] <= c_b[0] * c_b[0] + c_b[1] * c_b[1]:
        v2 = c_a
    else:
        v2 = c_b
    det = v1[0] * v2[1] - v1[1] * v2[0]
    if det == -r:
        v2 = (-v2[0], -v2[1])
        det = r
    assert det == r
    assert (v1[0] + lam * v1[1]) % r == 0
    assert (v2[0] + lam * v2[1]) % r == 0
    return v1, v2


def div_round_pos(num, den):
    """Exact nearest integer to num / den (den > 0), rounding half up."""
    return (num + (den >> 1)) // den


def glv_decompose(k, v1, v2, r):
    c1 = div_round_pos(v2[1] * k, r)
    c2 = div_round_pos(-v1[1] * k, r)
    k1 = k - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    return k1, k2


def wilson95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 5), round(min(1.0, mid + half), 5)]


def main():
    t0 = time.monotonic()
    G = (GX, GY)
    phiG = ((BETA * GX) % P, GY)
    assert (GY * GY - (GX ** 3 + 7)) % P == 0
    assert BETA != 1 and pow(BETA, 3, P) == 1
    assert LAM != 1 and (LAM * LAM + LAM + 1) % R == 0
    assert ec_mul(LAM, G) == phiG

    v1, v2 = glv_short_basis(R, LAM)
    rng = random.Random(0x5432383837)
    n_trials = 2000
    le_128 = 0
    max_bl = 0
    bl_hist = {}
    ec_checks = 0
    for i in range(n_trials):
        k = rng.randrange(1, R)
        k1, k2 = glv_decompose(k, v1, v2, R)
        assert (k1 + LAM * k2 - k) % R == 0
        if i < 20:
            lhs = ec_add(ec_mul(k1, G), ec_mul(k2, phiG))
            assert lhs == ec_mul(k, G)
            ec_checks += 1
        mbl = max(abs(k1).bit_length(), abs(k2).bit_length())
        bl_hist[str(mbl)] = bl_hist.get(str(mbl), 0) + 1
        if mbl > max_bl:
            max_bl = mbl
        if mbl <= 128:
            le_128 += 1

    frac = le_128 / n_trials
    ci = wilson95(le_128, n_trials)
    threshold = 0.99
    verdict = "supports" if frac >= threshold else "refutes"

    out = {
        "task": "T-2887",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "n_trials": n_trials,
        "congruence_ok": n_trials,
        "ec_spot_checks_ok": ec_checks,
        "le_128_count": le_128,
        "le_128_frac": round(frac, 5),
        "wilson95_ci": ci,
        "max_bit_length": max_bl,
        "bitlen_hist": dict(sorted(bl_hist.items(), key=lambda kv: int(kv[0]))),
        "v1_bits": [abs(v1[0]).bit_length(), abs(v1[1]).bit_length()],
        "v2_bits": [abs(v2[0]).bit_length(), abs(v2[1]).bit_length()],
        "threshold": threshold,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()
