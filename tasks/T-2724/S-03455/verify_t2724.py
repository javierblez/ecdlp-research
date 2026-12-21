#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 live experiment & verifier for T-2724 (Sidon vs random m=16 Pollard rho)."""
import json
import math
import random
import time

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

CURVES = [
    (196771, 179868, 144134, 196579, 139246, 38897),
    (198733, 27093, 138607, 198533, 124069, 147688),
    (135019, 63886, 5465, 134581, 3185, 128385),
    (137219, 25120, 51504, 136951, 118122, 49999),
    (396647, 342436, 109455, 396427, 113126, 157444),
    (486181, 484947, 141033, 486221, 326227, 132582),
    (303073, 5273, 87533, 303803, 158863, 144304),
    (495377, 8572, 274712, 495433, 97640, 449200),
    (938591, 892297, 326288, 936937, 831227, 601368),
    (585953, 202845, 116725, 586361, 393258, 211668),
    (941683, 189094, 805000, 940949, 18613, 410465),
    (580813, 372241, 207733, 580691, 337622, 348094),
    (1233641, 374026, 75547, 1233377, 250997, 430385),
    (1409519, 1231628, 1037524, 1411099, 248878, 1369766),
    (1851649, 860221, 135889, 1852073, 1709118, 617986),
    (1581607, 228092, 736549, 1579219, 590339, 964453),
    (2450813, 2288431, 721725, 2451461, 1611521, 419153),
    (2822557, 352867, 1870427, 2823047, 169539, 1984322),
    (2891927, 1454590, 1410736, 2893861, 2649884, 2522958),
    (2946941, 490968, 1170941, 2947099, 2136998, 2131157),
]


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    res = None
    cur = P
    while k:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def is_mod_sidon(vals, r):
    if len(set(vals)) != len(vals):
        return False
    diffs = set()
    m = len(vals)
    for i in range(m):
        vi = vals[i]
        for j in range(i + 1, m):
            d1 = (vi - vals[j]) % r
            d2 = (r - d1) % r
            if d1 == 0 or d1 in diffs or d2 in diffs:
                return False
            diffs.add(d1)
            diffs.add(d2)
    return len(diffs) == m * (m - 1)


def make_mod_sidon(r, rng, m=16):
    # Greedy randomized modular Sidon set (all m*(m-1) ordered diffs mod r distinct)
    while True:
        s = []
        used = set()
        for _ in range(m * 10):
            cand = rng.randrange(1, r)
            if cand in s:
                continue
            ok = True
            new_d = set()
            for v in s:
                d1 = (cand - v) % r
                d2 = (r - d1) % r
                if d1 == 0 or d1 in used or d2 in used or d1 == d2 or d1 in new_d or d2 in new_d:
                    ok = False
                    break
                new_d.add(d1)
                new_d.add(d2)
            if ok:
                s.append(cand)
                used.update(new_d)
                if len(s) == m:
                    return s


def make_rand_set(r, rng, m=16):
    s = set()
    while len(s) < m:
        s.add(rng.randrange(1, r))
    return sorted(s)


def rho_brent(P, Q, a, p, r, step_a, step_b, a0, b0, max_iters=None):
    """Standard r-adding Pollard rho with Brent cycle detection; counts every ec_add."""
    m = len(step_a)
    steps_pt = []
    for sa, sb in zip(step_a, step_b):
        steps_pt.append(ec_add(ec_mul(sa, P, a, p), ec_mul(sb, Q, a, p), a, p))
    if max_iters is None:
        max_iters = 40 * math.isqrt(r) + 10000

    # Initialize walk X0 = [a0]P + [b0]Q (counted as setup or separate? Identical across both arms;
    # we count every ec_add inside the walk loop!)
    xa, xb = a0, b0
    X = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
    ops = 0

    def step(pt, ca, cb):
        idx = 0 if pt is None else (pt[0] & 15)
        npt = ec_add(pt, steps_pt[idx], a, p)
        return npt, (ca + step_a[idx]) % r, (cb + step_b[idx]) % r

    # Brent's algorithm
    power = 1
    lam = 1
    T, ta, tb = X, xa, xb
    H, ha, hb = step(X, xa, xb)
    ops += 1
    while ops < max_iters:
        if T == H:
            db = (hb - tb) % r
            if db != 0:
                k = ((ta - ha) * pow(db, -1, r)) % r
                return k, ops
            # Degenerate collision (same a, b): restart deterministically
            a0 = (a0 + 1337) % r
            b0 = (b0 + 7919) % r
            X = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
            power = 1
            lam = 1
            T, ta, tb = X, a0, b0
            H, ha, hb = step(X, a0, b0)
            ops += 1
            continue
        if power == lam:
            T, ta, tb = H, ha, hb
            power *= 2
            lam = 0
        H, ha, hb = step(H, ha, hb)
        ops += 1
        lam += 1
    return None, ops


def main():
    t0 = time.monotonic()
    rng = random.Random(0x543237323452554e)
    seen_p = set()
    curve_stats = []
    cl_sidon = []
    cl_rand = []
    tot_solves = 0
    tot_sidon_sets_cert = 0
    tot_rand_already_sidon = 0
    non_sidon_rand_ops = []
    sidon_matched_to_nonsidon_ops = []

    for ci, (p, a, b, r, px, py) in enumerate(CURVES):
        assert p not in seen_p
        seen_p.add(p)
        assert 18 <= p.bit_length() <= 22 and 18 <= r.bit_length() <= 22
        assert is_prime(p) and is_prime(r)
        assert a != 0 and b != 0 and (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
        assert r * r > 16 * p and (p + 1 - r) ** 2 <= 4 * p
        P = (px, py)
        assert (py * py - (px ** 3 + a * px + b)) % p == 0
        assert ec_mul(r, P, a, p) is None

        s_ops = []
        r_ops = []
        r_sidon_cnt = 0
        sr = math.sqrt(r)
        for ti in range(50):
            n = rng.randrange(2, r - 1)
            Q = ec_mul(n, P, a, p)
            a0 = rng.randrange(1, r)
            b0 = rng.randrange(1, r)
            # Construct certified modular Sidon m=16 set and matched uniform random m=16 set
            sa = make_mod_sidon(r, rng, 16)
            assert is_mod_sidon(sa, r)
            tot_sidon_sets_cert += 1
            ra = make_rand_set(r, rng, 16)
            r_is_sid = is_mod_sidon(ra, r)
            if r_is_sid:
                r_sidon_cnt += 1
                tot_rand_already_sidon += 1
            # Use constant b_j = 1 so effective scalars e_j = a_j + n preserve exact modular Sidon property!
            step_b = [1] * 16
            # Avoid rare e_j == 0
            while any((x + n) % r == 0 for x in sa):
                sa = make_mod_sidon(r, rng, 16)
            while any((x + n) % r == 0 for x in ra):
                ra = make_rand_set(r, rng, 16)

            ks, os_ = rho_brent(P, Q, a, p, r, sa, step_b, a0, b0)
            assert ks == n and ec_mul(ks, P, a, p) == Q
            kr, or_ = rho_brent(P, Q, a, p, r, ra, step_b, a0, b0)
            assert kr == n and ec_mul(kr, P, a, p) == Q
            tot_solves += 2
            s_ops.append(os_ / sr)
            r_ops.append(or_ / sr)
            if not r_is_sid:
                non_sidon_rand_ops.append(or_ / sr)
                sidon_matched_to_nonsidon_ops.append(os_ / sr)

        ms = sum(s_ops) / 50.0
        mr = sum(r_ops) / 50.0
        cl_sidon.append(ms)
        cl_rand.append(mr)
        curve_stats.append([p.bit_length(), round(ms, 4), round(mr, 4), round(ms / mr, 4), r_sidon_cnt])

    # Pooled ratio & 20-curve cluster bootstrap 95% CI (B=5000)
    pooled_s = sum(cl_sidon) / 20.0
    pooled_r = sum(cl_rand) / 20.0
    ratio = pooled_s / pooled_r
    brng = random.Random(0x5432373234424f4f)
    B = 5000
    boots = []
    for _ in range(B):
        idx = [brng.randrange(20) for _ in range(20)]
        boots.append(sum(cl_sidon[i] for i in idx) / sum(cl_rand[i] for i in idx))
    boots.sort()
    ci = [round(boots[int(0.025 * B)], 5), round(boots[int(0.975 * B)], 5)]

    # Bit-size breakdown (4 curves each at 18..22 bits)
    by_bits = {}
    for bi, bits in enumerate((18, 19, 20, 21, 22)):
        sl = slice(bi * 4, bi * 4 + 4)
        ms = sum(cl_sidon[sl]) / 4.0
        mr = sum(cl_rand[sl]) / 4.0
        rs_frac = sum(curve_stats[i][4] for i in range(bi * 4, bi * 4 + 4)) / 200.0
        by_bits[str(bits)] = [round(ms, 4), round(mr, 4), round(ms / mr, 4), round(rs_frac, 4)]

    # Decision rule from T-2724
    if ratio <= 0.95 and ci[1] < 0.98:
        verdict = "supports"
    elif ratio >= 0.98 and ci[0] > 0.95:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    ns_ratio = (
        round(sum(sidon_matched_to_nonsidon_ops) / sum(non_sidon_rand_ops), 4)
        if non_sidon_rand_ops else None
    )

    out = {
        "task": "T-2724",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "curves_certified": 20,
        "solves_verified": tot_solves,
        "sidon_sets_certified": tot_sidon_sets_cert,
        "rand_already_sidon": tot_rand_already_sidon,
        "rand_already_sidon_frac": round(tot_rand_already_sidon / 1000.0, 4),
        "non_sidon_pairs": len(non_sidon_rand_ops),
        "sidon_vs_non_sidon_ratio": ns_ratio,
        "pooled_sidon_ops_sqrt_r": round(pooled_s, 4),
        "pooled_rand_ops_sqrt_r": round(pooled_r, 4),
        "pooled_ratio": round(ratio, 5),
        "ci95": ci,
        "by_bits": by_bits,
        "curve_stats": curve_stats,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print("ECDLP_RESULT_JSON: " + js)


if __name__ == "__main__":
    main()
