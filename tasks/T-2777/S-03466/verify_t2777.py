#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 live experiment & verifier for T-2777 (G6 vs plain Pollard rho)."""
import json
import math
import random
import time

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
J_TAB = 256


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


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    res = None
    cur = P
    while k:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def bsgs_prime_order_j0(p, P):
    sq = math.isqrt(p) + 1
    hw = 2 * sq + 2
    M = math.isqrt(hw) + 1
    baby = {}
    cur = None
    for j in range(M + 1):
        if cur is not None:
            baby[cur[0]] = j
        cur = ec_add(cur, P, p)
    Q0 = ec_mul(p + 1, P, p)
    G = ec_mul(2 * M, P, p)
    Gn = None if G is None else (G[0], (-G[1]) % p)
    Kmax = hw // (2 * M) + 2
    hits = set()
    for sgn, step in ((1, G), (-1, Gn)):
        R = Q0 if sgn == 1 else ec_add(Q0, step, p)
        start_i = 0 if sgn == 1 else 1
        for i in range(start_i, Kmax + 1):
            base = (p + 1) + sgn * i * (2 * M)
            if R is None:
                hits.add(base)
            elif R[0] in baby:
                j = baby[R[0]]
                for c in (base - j, base + j):
                    if c > 0 and ec_mul(c, P, p) is None:
                        hits.add(c)
            R = ec_add(R, step, p)
    if len(hits) == 1:
        r = next(iter(hits))
        if r * r > 16 * p and is_prime(r) and (p + 1 - r) ** 2 <= 4 * p:
            return r
    return None


def cube_root_unity(mod):
    assert (mod - 1) % 3 == 0
    g = 2
    while True:
        w = pow(g, (mod - 1) // 3, mod)
        if w != 1 and pow(w, 3, mod) == 1:
            return w
        g += 1


def canon_g6(pt, ca, cb, beta, beta2, lam, lam2, p, r, half_p):
    if pt is None:
        return None, ca, cb
    x, y = pt
    x1 = (x * beta) % p
    x2 = (x * beta2) % p
    if x <= x1 and x <= x2:
        cx, mul = x, 1
    elif x1 <= x2:
        cx, mul = x1, lam
    else:
        cx, mul = x2, lam2
    if y > half_p:
        cy = p - y
        mul = (r - mul) % r
    else:
        cy = y
    return (cx, cy), (ca * mul) % r, (cb * mul) % r


def mix64(x):
    z = x & 0xffffffffffffffff
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & 0xffffffffffffffff
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & 0xffffffffffffffff
    return (z ^ (z >> 31)) & 0xffffffffffffffff


def rho_brent(P, Q, p, r, beta, beta2, lam, lam2, steps_pt, step_a, step_b, a0, b0, g6=False):
    half_p = p >> 1
    max_ops = 40 * math.isqrt(r) + 5000
    X = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
    xa, xb = a0, b0
    if g6:
        X, xa, xb = canon_g6(X, xa, xb, beta, beta2, lam, lam2, p, r, half_p)
    ops = 0
    escapes = 0
    hist = [] if not g6 else [X[0] if X is not None else -1]

    def step(pt, ca, cb, hist_ref):
        nonlocal escapes
        cx = -1 if pt is None else pt[0]
        idx = mix64(cx) & (J_TAB - 1)
        if g6:
            lag = 0
            lim = min(len(hist_ref) - 1, 16)
            for l in range(2, lim + 1):
                if hist_ref[-1 - l] == cx:
                    lag = l
                    break
            if lag != 0:
                escapes += 1
                idx = (idx + 1) & (J_TAB - 1)
        npt = ec_add(pt, steps_pt[idx], p)
        na = (ca + step_a[idx]) % r
        nb = (cb + step_b[idx]) % r
        if g6:
            npt, na, nb = canon_g6(npt, na, nb, beta, beta2, lam, lam2, p, r, half_p)
            hist_ref.append(-1 if npt is None else npt[0])
            if len(hist_ref) > 20:
                del hist_ref[0]
        return npt, na, nb

    power = 1
    l_cnt = 1
    T, ta, tb = X, xa, xb
    H, ha, hb = step(X, xa, xb, hist)
    ops += 1
    while ops < max_ops:
        if T == H:
            db = (hb - tb) % r
            if db != 0:
                k = ((ta - ha) * pow(db, -1, r)) % r
                return k, ops, escapes
            # Degenerate collision: deterministic restart
            a0 = (a0 + 1337) % r
            b0 = (b0 + 7919) % r
            X = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
            xa, xb = a0, b0
            if g6:
                X, xa, xb = canon_g6(X, xa, xb, beta, beta2, lam, lam2, p, r, half_p)
                hist = [-1 if X is None else X[0]]
            power = 1
            l_cnt = 1
            T, ta, tb = X, xa, xb
            H, ha, hb = step(X, xa, xb, hist)
            ops += 1
            continue
        if power == l_cnt:
            T, ta, tb = H, ha, hb
            power *= 2
            l_cnt = 0
        H, ha, hb = step(H, ha, hb, hist)
        ops += 1
        l_cnt += 1
    return None, ops, escapes


def main():
    t0 = time.monotonic()
    rng = random.Random(0x54323737374736)
    seen_p = set()
    curves = []
    for bits in (16, 17, 18, 19):
        lo, hi = 1 << (bits - 1), (1 << bits) - 1
        got = 0
        while got < 4:
            p = rng.randrange(lo | 1, hi, 2)
            if p % 3 != 1 or p in seen_p or not is_prime(p):
                continue
            b = rng.randrange(1, p)
            P = None
            for _ in range(15):
                x = rng.randrange(1, p)
                rhs = (x * x * x + b) % p
                if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                    y = tonelli(rhs, p)
                    if (y * y) % p == rhs:
                        P = (x, y)
                        break
            if P is None:
                continue
            r = bsgs_prime_order_j0(p, P)
            if r is None or r.bit_length() != bits or (r - 1) % 3 != 0:
                continue
            beta = cube_root_unity(p)
            beta2 = (beta * beta) % p
            lam = cube_root_unity(r)
            phiP = ((beta * P[0]) % p, P[1])
            if ec_mul(lam, P, p) != phiP:
                lam = (lam * lam) % r
            assert ec_mul(lam, P, p) == phiP
            lam2 = (lam * lam) % r
            seen_p.add(p)
            curves.append((p, b, r, P, beta, beta2, lam, lam2))
            got += 1

    plain_all = []
    g6_all = []
    esc_all = 0
    curve_stats = []
    tot_solves = 0

    for ci, (p, b, r, P, beta, beta2, lam, lam2) in enumerate(curves):
        assert is_prime(p) and p % 3 == 1 and is_prime(r)
        assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0
        assert ec_mul(r, P, p) is None
        cp_list = []
        cg_list = []
        c_esc = 0
        for ti in range(25):
            n = rng.randrange(2, r - 1)
            Q = ec_mul(n, P, p)
            step_a = [rng.randrange(1, r) for _ in range(J_TAB)]
            step_b = [rng.randrange(1, r) for _ in range(J_TAB)]
            steps_pt = [ec_add(ec_mul(sa, P, p), ec_mul(sb, Q, p), p) for sa, sb in zip(step_a, step_b)]
            a0 = rng.randrange(1, r)
            b0 = rng.randrange(1, r)

            kp, op, _ = rho_brent(P, Q, p, r, beta, beta2, lam, lam2, steps_pt, step_a, step_b, a0, b0, g6=False)
            assert kp == n and ec_mul(kp, P, p) == Q
            kg, og, eg = rho_brent(P, Q, p, r, beta, beta2, lam, lam2, steps_pt, step_a, step_b, a0, b0, g6=True)
            assert kg == n and ec_mul(kg, P, p) == Q

            tot_solves += 2
            plain_all.append(op)
            g6_all.append(og)
            cp_list.append(op)
            cg_list.append(og)
            c_esc += eg
            esc_all += eg
        sr = math.sqrt(r)
        mp = sum(cp_list) / 25.0
        mg = sum(cg_list) / 25.0
        curve_stats.append([p.bit_length(), p, r, round(mp / sr, 3), round(mg / sr, 3), round(mp / mg, 4), c_esc])

    ratio = sum(plain_all) / sum(g6_all)
    # 1,000-replicate paired bootstrap 95% CI
    brng = random.Random(0x5432373737424f4f)
    B = 1000
    n_pairs = len(plain_all)
    boots = []
    for _ in range(B):
        sp = 0
        sg = 0
        for _ in range(n_pairs):
            j = brng.randrange(n_pairs)
            sp += plain_all[j]
            sg += g6_all[j]
        boots.append(sp / sg)
    boots.sort()
    ci = [round(boots[int(0.025 * B)], 4), round(boots[int(0.975 * B)], 4)]

    # Bit-size summary
    by_bits = {}
    for bi, bits in enumerate((16, 17, 18, 19)):
        sl = slice(bi * 100, bi * 100 + 100)
        by_bits[str(bits)] = round(sum(plain_all[sl]) / sum(g6_all[sl]), 4)

    sqrt6 = math.sqrt(6.0)
    if 2.08 <= ratio <= 2.82 and ci[0] <= sqrt6 <= ci[1]:
        verdict = "supports"
    elif (ratio < 1.80 and ci[1] < 1.80) or (ratio > 3.10 and ci[0] > 3.10):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2777",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "curves_certified": 16,
        "solves_verified": tot_solves,
        "pairs": n_pairs,
        "sqrt6": round(sqrt6, 4),
        "mean_plain_steps": round(sum(plain_all) / n_pairs, 2),
        "mean_g6_steps": round(sum(g6_all) / n_pairs, 2),
        "pooled_ratio": round(ratio, 4),
        "ci95_paired_1000": ci,
        "g6_escapes_total": esc_all,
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
