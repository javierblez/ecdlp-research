#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2720 (Maurer E_aux/F_r smoothness vs Dickman rho)."""
import base64
import hashlib
import json
import math
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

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

def tonelli(rhs, p):
    if rhs == 0:
        return 0
    if p % 4 == 3:
        return pow(rhs, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(rhs, q, p)
    r = pow(rhs, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r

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

def exact_bsgs_verify(p, a, b, d_nqr, N_claimed):
    hw = 2 * math.isqrt(p) + 2
    lo = p + 1 - hw
    hi = p + 1 + hw
    atw = (a * d_nqr * d_nqr) % p
    btw = (b * d_nqr * d_nqr * d_nqr) % p
    L_e = 1
    L_t = 1
    x = 0
    while True:
        fe = ((lo + L_e - 1) // L_e) * L_e
        if fe <= hi and fe + L_e > hi:
            return fe == N_claimed
        ft = ((lo + L_t - 1) // L_t) * L_t
        if ft <= hi and ft + L_t > hi:
            return (2 * (p + 1) - ft) == N_claimed
        rhs = (x * x * x + a * x + b) % p
        x += 1
        if rhs == 0:
            L_e = math.lcm(L_e, 2)
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            P = (x - 1, tonelli(rhs, p))
            if ec_mul(L_e, P, a, p) is None:
                continue
            aa, pp = a, p
            is_tw = False
        else:
            x0 = ((x - 1) * d_nqr) % p
            rt = (x0 * x0 * x0 + atw * x0 + btw) % p
            P = (x0, tonelli(rt, p))
            if ec_mul(L_t, P, atw, p) is None:
                continue
            aa, pp = atw, p
            is_tw = True
        M = math.isqrt(hi - lo) + 2
        baby = {}
        cur = None
        for j in range(M + 1):
            if cur is not None:
                baby[cur[0]] = j
            cur = ec_add(cur, P, aa, pp)
        G = ec_mul(2 * M, P, aa, pp)
        R = ec_mul(lo, P, aa, pp)
        mult = None
        for i in range((hi - lo) // (2 * M) + 3):
            base = lo + i * 2 * M
            if R is None and lo <= base <= hi:
                mult = base
                break
            if R is not None and R[0] in baby:
                j = baby[R[0]]
                for c in (base + j, base - j):
                    if lo <= c <= hi and ec_mul(c, P, aa, pp) is None:
                        mult = c
                        break
                if mult is not None:
                    break
            R = ec_add(R, G, aa, pp)
        assert mult is not None
        ord_p = mult
        tmp = ord_p
        f = 2
        while f * f <= tmp:
            if tmp % f == 0:
                while tmp % f == 0:
                    tmp //= f
                while ord_p % f == 0 and ec_mul(ord_p // f, P, aa, pp) is None:
                    ord_p //= f
            f += 1 if f == 2 else 2
        if tmp > 1 and ord_p % tmp == 0 and ec_mul(ord_p // tmp, P, aa, pp) is None:
            ord_p //= tmp
        if is_tw:
            L_t = math.lcm(L_t, ord_p)
        else:
            L_e = math.lcm(L_e, ord_p)

def max_prime_factor(n):
    m = 1
    while (n & 1) == 0:
        m = 2
        n >>= 1
    f = 3
    while f * f <= n:
        if n % f == 0:
            m = f
            while n % f == 0:
                n //= f
        f += 2
    if n > 1:
        m = n
    return m

def int_root_floor(r, num, den):
    # largest B with B^num <= r^den
    target = r ** den
    B = int(round(target ** (1.0 / num)))
    while (B + 1) ** num <= target:
        B += 1
    while B ** num > target:
        B -= 1
    return B

def dickman_rho_2_to_3(u):
    # Exact for u in [2, 3]: rho(u) = 1 - ln(u) + int_2^u ln(t-1)/t dt
    if u <= 2.0:
        return 1.0 - math.log(u)
    steps = 1000
    a, b = 2.0, u
    h = (b - a) / steps
    s = math.log(a - 1.0) / a + math.log(b - 1.0) / b
    for i in range(1, steps):
        t = a + i * h
        s += (4.0 if i & 1 else 2.0) * (math.log(t - 1.0) / t)
    return 1.0 - math.log(u) + s * h / 3.0

def wilson_ci95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    ctr = (p + z * z / (2.0 * n)) / den
    hw = (z / den) * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n))
    return [round(ctr - hw, 5), round(ctr + hw, 5)]

def main():
    t0 = time.monotonic()
    with open("t2720_pack.b64") as f:
        b64 = f.read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2720P1\0"

    pos = 8
    primes = []
    seen_r = set()
    for _ in range(40):
        r, d_nqr = struct.unpack_from("<IH", raw, pos)
        pos += 6
        assert r not in seen_r
        seen_r.add(r)
        assert is_prime(r)
        assert pow(d_nqr, (r - 1) // 2, r) == r - 1
        primes.append((r, d_nqr))
    assert sum(1 for r, _ in primes if r.bit_length() == 24) == 20
    assert sum(1 for r, _ in primes if r.bit_length() == 28) == 20

    u_specs = [("2.0", 2, 1), ("2.5", 5, 2), ("3.0", 3, 1)]
    rho = {name: dickman_rho_2_to_3(float(name)) for name, _, _ in u_specs}
    counts = {name: {"all": 0, "24": 0, "28": 0} for name, _, _ in u_specs}
    spot_ok = 0
    all_ok = 0
    # Even-order share diagnostic
    even_cnt = 0

    for pi, (r, d_nqr) in enumerate(primes):
        bkey = str(r.bit_length())
        Bs = {name: int_root_floor(r, num, den) for name, num, den in u_specs}
        for ci in range(200):
            a, b, tr = struct.unpack_from("<IIi", raw, pos)
            pos += 12
            assert (4 * pow(a, 3, r) + 27 * pow(b, 2, r)) % r != 0
            assert tr * tr <= 4 * r
            N = r + 1 - tr
            N_tw = r + 1 + tr
            if (N & 1) == 0:
                even_cnt += 1
            # Verify [N]P = O on E or [N_tw]Q = O on E' deterministically for every curve
            rhs = (1 + a + b) % r  # x = 1
            if rhs == 0:
                assert (N & 1) == 0
            elif pow(rhs, (r - 1) // 2, r) == 1:
                P = (1, tonelli(rhs, r))
                assert ec_mul(N, P, a, r) is None
            else:
                atw = (a * d_nqr * d_nqr) % r
                btw = (b * d_nqr * d_nqr * d_nqr) % r
                x0 = d_nqr % r
                rt = (pow(x0, 3, r) + atw * x0 + btw) % r
                Q = (x0, tonelli(rt, r))
                assert ec_mul(N_tw, Q, atw, r) is None
            all_ok += 1
            # Full independent BSGS re-check on 1 curve per prime (40 curves total)
            if ci == 0:
                assert exact_bsgs_verify(r, a, b, d_nqr, N)
                spot_ok += 1
            mpf = max_prime_factor(N)
            for name, _, _ in u_specs:
                if mpf <= Bs[name]:
                    counts[name]["all"] += 1
                    counts[name][bkey] += 1
    assert pos == len(raw), f"tail {pos} != {len(raw)}"

    stats = {}
    sup_cnt = 0
    ref_flag = False
    for name, _, _ in u_specs:
        k_all = counts[name]["all"]
        p_all = k_all / 8000.0
        ci_all = wilson_ci95(k_all, 8000)
        ru = rho[name]
        rat = p_all / ru
        cov = ci_all[0] <= ru <= ci_all[1]
        if 0.75 <= rat <= 1.25 and cov:
            sup_cnt += 1
        if (rat < 0.60 or rat > 1.40) and not cov:
            ref_flag = True
        p24 = counts[name]["24"] / 4000.0
        p28 = counts[name]["28"] / 4000.0
        stats[name] = {
            "rho": round(ru, 5),
            "k": k_all,
            "frac": round(p_all, 5),
            "ratio": round(rat, 4),
            "ci95": ci_all,
            "covers_rho": cov,
            "ratio_24": round(p24 / ru, 4),
            "ratio_28": round(p28 / ru, 4),
            "ci95_24": wilson_ci95(counts[name]["24"], 4000),
            "ci95_28": wilson_ci95(counts[name]["28"], 4000),
        }

    if ref_flag:
        verdict = "refutes"
    elif sup_cnt >= 2:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2720",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "primes": 40,
        "curves": all_ok,
        "bsgs_spot_verified": spot_ok,
        "even_order_frac": round(even_cnt / 8000.0, 4),
        "stats": stats,
        "supports_u_count": sup_cnt,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print("ECDLP_RESULT_JSON: " + js)

if __name__ == "__main__":
    main()
