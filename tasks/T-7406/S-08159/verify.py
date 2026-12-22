#!/usr/bin/env python3
# T-7406: C3-F5Target.2 -- finite-B scaling of C3-orbit 3- and 4-summand
# target-decomposition yield on deterministic prime-order j=0 curves.
# Pure Python stdlib. Deterministic. No external code executed.
import json
import math
import random
import sys
import time

SEED = 828705
BITS = [16, 16, 17, 17, 18, 18]
BS = [12, 20, 30]
NTARG = 100
KS = (3, 4)
BOOT_REPS = 5000


# ----------------------------- field / curve helpers -----------------------------
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b % p, t * b * b % p, b * b % p, i
    return r


def eadd(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def eneg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def emul(k, P, p):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k:
        if k & 1:
            R = eadd(R, Q, p)
        Q = eadd(Q, Q, p)
        k >>= 1
    return R


def oncurve(P, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + b)) % p == 0


def corners_traces(p):
    # 4p = A^2 + 27 B^2 with A == 1 mod 3 gives the six CM traces
    # +-|A|, +-|(A+9B)/2|, +-|(A-9B)/2|.
    for b in range(1, math.isqrt(4 * p // 27) + 2):
        s = 4 * p - 27 * b * b
        if s < 0:
            continue
        a = math.isqrt(s)
        if a * a == s and a > 0:
            if a % 3 == 2:
                a = -a
            if a % 3 != 1:
                continue
            ms = sorted(set([abs(a), abs((a + 9 * b) // 2), abs((a - 9 * b) // 2)]))
            return (a, b, ms)
    return None


def find_b_P(p, r):
    for b in range(1, p):
        P = None
        for x in range(p):
            rhs = (x * x % p * x + b) % p
            if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = sqrt_mod(rhs, p)
            if y * y % p != rhs or y == 0:
                continue
            P = (x, y)
            break
        if P is None:
            continue
        if emul(r, P, p) is None:
            return b, P
    return None


def gen_curves():
    rng = random.Random(SEED)
    out = []
    for tb in BITS:
        while True:
            p = rng.randrange(1 << (tb - 1), 1 << tb) | 1
            if p % 3 != 1 or not is_prime(p):
                continue
            ct = corners_traces(p)
            if ct is None:
                continue
            A, Bc, ms = ct
            r = None
            for m in ms:
                for t in (m, -m):
                    cand = p + 1 - t
                    if (cand > 3 and cand != p and is_prime(cand)
                            and cand % 3 == 1
                            and (1 << (tb - 1)) <= cand < (1 << tb)):
                        r = cand
                        break
                if r is not None:
                    break
            if r is None:
                continue
            bp = find_b_P(p, r)
            if bp is None:
                continue
            b, P = bp
            out.append({"bits": tb, "p": p, "b": b, "r": r, "P": P,
                        "A": A, "Bc": Bc, "traces": ms})
            break
    return out


def find_omega(p):
    h = 2
    while True:
        w = pow(h, (p - 1) // 3, p)
        if w != 1:
            assert pow(w, 3, p) == 1 and (w * w + w + 1) % p == 0
            return w
        h += 1


def bsgs_dlog(Q, P, order, p):
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = eadd(cur, P, p)
    factor = eneg(emul(m, P, p), p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            ans = (i * m + table[gamma]) % order
            if emul(ans, P, p) == Q:
                return ans
        gamma = eadd(gamma, factor, p)
    return None


# ----------------------------- factor bases -----------------------------
def build_fx(p, b, B, rng):
    xs = []
    used = set()
    while len(xs) < B:
        x = rng.randrange(1, p)
        if x in used:
            continue
        rhs = (x * x % p * x + b) % p
        if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = sqrt_mod(rhs, p)
        if y == 0 or y * y % p != rhs:
            continue
        used.add(x)
        xs.append(x)
    ys = [sqrt_mod((x * x % p * x + b) % p, p) for x in xs]
    assert len(xs) == B and len(set(xs)) == B
    assert all(y != 0 and (y * y - (x * x % p * x + b)) % p == 0
               for x, y in zip(xs, ys))
    return xs, ys


def build_fu(p, b, omega, B, rng):
    xs = []
    ys = []
    orbits = []
    used_u = set()
    used_x = set()
    w2 = omega * omega % p
    while len(orbits) < B:
        x = rng.randrange(1, p)
        u = x * x % p * x % p
        if u == 0 or u in used_u:
            continue
        rhs = (u + b) % p
        if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = sqrt_mod(rhs, p)
        if y == 0 or y * y % p != rhs:
            continue
        roots = [x, omega * x % p, w2 * x % p]
        if len(set(roots)) != 3 or any(z == 0 for z in roots):
            continue
        if any(z in used_x for z in roots):
            continue
        # exact on-curve check for all three orbit roots
        for z in roots:
            assert (y * y - (z * z % p * z + b)) % p == 0
            assert z * z % p * z % p == u
        used_u.add(u)
        orbits.append(u)
        for z in roots:
            used_x.add(z)
            xs.append(z)
            ys.append(y)
    assert len(xs) == 3 * B and len(set(xs)) == 3 * B
    return xs, ys, orbits


# ----------------------------- MITM counting -----------------------------
def build_pair_table(xs, ys, p):
    M = len(xs)
    tab = {}
    for i in range(M):
        Pi = (xs[i], ys[i])
        Ni = (xs[i], (-ys[i]) % p)
        for j in range(i + 1, M):
            Pj = (xs[j], ys[j])
            Nj = (xs[j], (-ys[j]) % p)
            Spp = eadd(Pi, Pj, p)
            Spm = eadd(Pi, Nj, p)
            assert Spp is not None and Spm is not None
            for S, si, sj in (
                (Spp, 1, 1),
                (eneg(Spp, p), -1, -1),
                (Spm, 1, -1),
                (eneg(Spm, p), -1, 1),
            ):
                tab.setdefault(S, []).append((i, j, si, sj))
    return tab


def batch_sub_points(R, points, p):
    """Return [R - S for S in points], using one modular inversion (batch)."""
    xr, yr = R
    res = [None] * len(points)
    idxs = []
    dens = []
    for idx, S in enumerate(points):
        xs, ys = S
        if xs == xr:
            if ys == yr:
                res[idx] = None          # R - R = O
            else:
                res[idx] = eadd(R, R, p)  # R - (-R) = 2R
            continue
        idxs.append(idx)
        dens.append((xs - xr) % p)
    n = len(dens)
    if n:
        pref = [1] * (n + 1)
        acc = 1
        for t, d in enumerate(dens):
            acc = acc * d % p
            pref[t + 1] = acc
        inv_acc = pow(acc, -1, p)
        invs = [0] * n
        for t in range(n - 1, -1, -1):
            invs[t] = inv_acc * pref[t] % p
            inv_acc = inv_acc * dens[t] % p
        for t, idx in enumerate(idxs):
            xs, ys = points[idx]
            # R + (-S): slope = ((-ys) - yr) / (xs - xr)
            lam = ((-ys - yr) * invs[t]) % p
            xT = (lam * lam - xr - xs) % p
            yT = (lam * (xr - xT) - yr) % p
            res[idx] = (xT, yT)
    return res


def count_triples(R, xs, ys, tab, p):
    M = len(xs)
    hits = {}
    verifications = 0
    failed = 0
    trivial = 0
    repeated_rejected = 0
    for k in range(M):
        xk, yk = xs[k], ys[k]
        Pk = (xk, yk)
        Nk = (xk, (-yk) % p)
        for sk in (1, -1):
            T = eadd(R, Nk if sk == 1 else Pk, p)
            if T is None:
                continue
            cand = tab.get(T)
            if not cand:
                continue
            for i, j, si, sj in cand:
                if i == k or j == k:
                    repeated_rejected += 1
                    continue
                key = tuple(sorted((i, j, k)))
                if key in hits:
                    continue
                Pi = (xs[i], ys[i] if si == 1 else (-ys[i]) % p)
                Pj = (xs[j], ys[j] if sj == 1 else (-ys[j]) % p)
                Pk_s = (xk, yk if sk == 1 else (-yk) % p)
                S = eadd(eadd(Pi, Pj, p), Pk_s, p)
                verifications += 1
                if S != R:
                    failed += 1
                    continue
                bad = (Pi == eneg(Pj, p) or Pi == eneg(Pk_s, p)
                       or Pj == eneg(Pk_s, p))
                if bad:
                    trivial += 1
                    continue
                hits[key] = ((i, si), (j, sj), (k, sk))
    return len(hits), verifications, failed, trivial, repeated_rejected


def count_quads(R, xs, ys, tab, keys, xkeys, p):
    xr, yr = R
    hits = {}
    verifications = 0
    failed = 0
    trivial = 0
    repeated_rejected = 0

    ne_keys = []
    dens = []
    special = []
    for S in keys:
        xsS, ysS = S
        if xsS == xr:
            if ysS != yr:
                special.append((S, eadd(R, R, p)))  # R - (-R) = 2R
            # if ysS == yr then S == R and R - S = O, not a tab point
            continue
        ne_keys.append(S)
        dens.append((xsS - xr) % p)

    m = len(dens)
    invs = [0] * m
    if m:
        pref = [1] * (m + 1)
        acc = 1
        for t in range(m):
            acc = acc * dens[t] % p
            pref[t + 1] = acc
        inv_acc = pow(acc, -1, p)
        for t in range(m - 1, -1, -1):
            invs[t] = inv_acc * pref[t] % p
            inv_acc = inv_acc * dens[t] % p

    # Rare xs == xr cases handled directly.
    for S, T in special:
        if S > T:
            continue
        L2 = tab.get(T)
        if L2 is None:
            continue
        L1 = tab[S]
        for i, j, si, sj in L1:
            for k, l, sk, sl in L2:
                if i == k or i == l or j == k or j == l:
                    repeated_rejected += 1
                    continue
                key = tuple(sorted((i, j, k, l)))
                if key in hits:
                    continue
                Pi = (xs[i], ys[i] if si == 1 else (-ys[i]) % p)
                Pj = (xs[j], ys[j] if sj == 1 else (-ys[j]) % p)
                Pk = (xs[k], ys[k] if sk == 1 else (-ys[k]) % p)
                Pl = (xs[l], ys[l] if sl == 1 else (-ys[l]) % p)
                Ssum = eadd(eadd(Pi, Pj, p), eadd(Pk, Pl, p), p)
                verifications += 1
                if Ssum != R:
                    failed += 1
                    continue
                pts = (Pi, Pj, Pk, Pl)
                bad = False
                for a in range(4):
                    for b in range(a + 1, 4):
                        if pts[a] == eneg(pts[b], p):
                            bad = True
                if bad:
                    trivial += 1
                    continue
                hits[key] = ((i, si), (j, sj), (k, sk), (l, sl))

    for S, inv in zip(ne_keys, invs):
        xsS, ysS = S
        lam = ((-ysS - yr) * inv) % p
        xT = (lam * lam - xr - xsS) % p
        if xT not in xkeys:
            continue
        yT = (lam * (xr - xT) - yr) % p
        T = (xT, yT)
        if S > T:
            continue
        L2 = tab.get(T)
        if L2 is None:
            continue
        L1 = tab[S]
        for i, j, si, sj in L1:
            for k, l, sk, sl in L2:
                if i == k or i == l or j == k or j == l:
                    repeated_rejected += 1
                    continue
                key = tuple(sorted((i, j, k, l)))
                if key in hits:
                    continue
                Pi = (xs[i], ys[i] if si == 1 else (-ys[i]) % p)
                Pj = (xs[j], ys[j] if sj == 1 else (-ys[j]) % p)
                Pk = (xs[k], ys[k] if sk == 1 else (-ys[k]) % p)
                Pl = (xs[l], ys[l] if sl == 1 else (-ys[l]) % p)
                Ssum = eadd(eadd(Pi, Pj, p), eadd(Pk, Pl, p), p)
                verifications += 1
                if Ssum != R:
                    failed += 1
                    continue
                pts = (Pi, Pj, Pk, Pl)
                bad = False
                for a in range(4):
                    for b in range(a + 1, 4):
                        if pts[a] == eneg(pts[b], p):
                            bad = True
                if bad:
                    trivial += 1
                    continue
                hits[key] = ((i, si), (j, sj), (k, sk), (l, sl))
    return len(hits), verifications, failed, trivial, repeated_rejected


# ----------------------------- bootstrap CIs -----------------------------
def percentile_ci(vals):
    vals.sort()
    if not vals:
        return None
    lo = vals[int(0.025 * (len(vals) - 1))]
    hi = vals[int(0.975 * (len(vals) - 1))]
    return [lo, hi]


def curve_paired_bootstrap(cu_by_curve, cx_by_curve, seed):
    rng = random.Random(seed)
    n = len(cu_by_curve)
    vals = []
    for _ in range(BOOT_REPS):
        su = 0
        sx = 0
        for _ in range(n):
            i = rng.randrange(n)
            su += cu_by_curve[i]
            sx += cx_by_curve[i]
        if sx > 0:
            vals.append(su / sx)
    return percentile_ci(vals)


# ----------------------------- main experiment -----------------------------
def main():
    t0 = time.time()
    curves = gen_curves()
    assert len(curves) == 6

    # Certify every curve and derive omega / lambda.
    meta = []
    for ci, c in enumerate(curves):
        p, b, r, P = c["p"], c["b"], c["r"], c["P"]
        A, Bc = c["A"], c["Bc"]
        assert is_prime(p) and p % 3 == 1
        assert is_prime(r) and r != p
        assert A * A + 27 * Bc * Bc == 4 * p
        assert A * A + 3 * (3 * Bc) * (3 * Bc) == 4 * p
        assert A % 3 == 1
        assert (r - (p + 1)) ** 2 <= 4 * p
        cand_traces = [p + 1 - r]
        assert cand_traces[0] in c["traces"] or -cand_traces[0] in c["traces"]
        assert r > 4 * math.isqrt(p) + 4  # Hasse width < r => order is exactly r
        assert oncurve(P, b, p) and P is not None and P[1] != 0
        assert emul(r, P, p) is None
        omega = find_omega(p)
        phiP = ((omega * P[0]) % p, P[1])
        assert oncurve(phiP, b, p)
        assert phiP != P and phiP != eneg(P, p)
        lam = bsgs_dlog(phiP, P, r, p)
        assert lam is not None
        assert (lam * lam + lam + 1) % r == 0
        assert emul(lam, P, p) == phiP
        meta.append({
            "index": ci, "bits": c["bits"], "p": p, "b": b, "r": r,
            "A": A, "Bc": Bc, "omega": omega, "lambda": lam,
            "cornacchia_ok": True, "order_r_ok": True, "lambda_ok": True,
        })

    # counts[ci][B][k] = {"x": [per-target hits], "u": [per-target hits]}
    counts = {}
    all_per_curve = []
    global_verifications = 0
    global_failed = 0
    global_trivial = 0
    global_repeated = 0

    for ci, c in enumerate(curves):
        p, b, r, P = c["p"], c["b"], c["r"], c["P"]
        omega = meta[ci]["omega"]
        # 100 distinct deterministic targets, shared across B and k for this curve
        rng_t = random.Random(SEED + 1009 * ci + 37)
        cs = []
        seen_c = set()
        while len(cs) < NTARG:
            cc = rng_t.randrange(1, r)
            if cc in seen_c:
                continue
            seen_c.add(cc)
            cs.append(cc)
        targets = [emul(cc, P, p) for cc in cs]
        assert len(set(targets)) == NTARG
        assert all(R is not None and oncurve(R, b, p) for R in targets)

        counts[ci] = {}
        per_B_meta = {}
        for B in BS:
            rng_x = random.Random(SEED + 1009 * ci + 101 + 31 * B)
            rng_u = random.Random(SEED + 1009 * ci + 211 + 31 * B)
            fx_x, fx_y = build_fx(p, b, B, rng_x)
            fu_x, fu_y, fu_orbits = build_fu(p, b, omega, B, rng_u)
            tab_x = build_pair_table(fx_x, fx_y, p)
            tab_u = build_pair_table(fu_x, fu_y, p)
            keys_x = list(tab_x.keys())
            keys_u = list(tab_u.keys())
            xkeys_x = {S[0] for S in keys_x}
            xkeys_u = {S[0] for S in keys_u}
            counts[ci][B] = {}
            for k in KS:
                if k == 3:
                    arr_x = []
                    arr_u = []
                    cell_stats = {
                        "x": {"verifications": 0, "failed": 0, "trivial": 0, "repeated_rejected": 0},
                        "u": {"verifications": 0, "failed": 0, "trivial": 0, "repeated_rejected": 0},
                    }
                    for R in targets:
                        hx, vx, fxb, tx, rx = count_triples(R, fx_x, fx_y, tab_x, p)
                        hu, vu, fub, tu, ru = count_triples(R, fu_x, fu_y, tab_u, p)
                        arr_x.append(hx)
                        arr_u.append(hu)
                        cell_stats["x"]["verifications"] += vx
                        cell_stats["x"]["failed"] += fxb
                        cell_stats["x"]["trivial"] += tx
                        cell_stats["x"]["repeated_rejected"] += rx
                        cell_stats["u"]["verifications"] += vu
                        cell_stats["u"]["failed"] += fub
                        cell_stats["u"]["trivial"] += tu
                        cell_stats["u"]["repeated_rejected"] += ru
                else:
                    arr_x = []
                    arr_u = []
                    cell_stats = {
                        "x": {"verifications": 0, "failed": 0, "trivial": 0, "repeated_rejected": 0},
                        "u": {"verifications": 0, "failed": 0, "trivial": 0, "repeated_rejected": 0},
                    }
                    for R in targets:
                        hx, vx, fxb, tx, rx = count_quads(R, fx_x, fx_y, tab_x, keys_x, xkeys_x, p)
                        hu, vu, fub, tu, ru = count_quads(R, fu_x, fu_y, tab_u, keys_u, xkeys_u, p)
                        arr_x.append(hx)
                        arr_u.append(hu)
                        cell_stats["x"]["verifications"] += vx
                        cell_stats["x"]["failed"] += fxb
                        cell_stats["x"]["trivial"] += tx
                        cell_stats["x"]["repeated_rejected"] += rx
                        cell_stats["u"]["verifications"] += vu
                        cell_stats["u"]["failed"] += fub
                        cell_stats["u"]["trivial"] += tu
                        cell_stats["u"]["repeated_rejected"] += ru
                counts[ci][B][k] = {"x": arr_x, "u": arr_u, "stats": cell_stats}
                for typ in ("x", "u"):
                    st = cell_stats[typ]
                    global_verifications += st["verifications"]
                    global_failed += st["failed"]
                    global_trivial += st["trivial"]
                    global_repeated += st["repeated_rejected"]
            per_B_meta[str(B)] = {
                "Fx_x_count": len(fx_x), "Fu_x_count": len(fu_x),
                "Fu_orbits": len(fu_orbits),
                "pair_table_x_keys": len(keys_x), "pair_table_u_keys": len(keys_u),
            }
        all_per_curve.append({
            "index": ci, "bits": c["bits"], "p": p, "b": b, "r": r,
            "A": c["A"], "Bc": c["Bc"],
            "omega": meta[ci]["omega"], "lambda": meta[ci]["lambda"],
            "factor_bases": per_B_meta,
        })

    # Pool cells, predictions, relative errors, paired bootstrap CIs.
    cells = []
    for k in KS:
        for B in BS:
            hu_by_curve = [sum(counts[ci][B][k]["u"]) for ci in range(6)]
            hx_by_curve = [sum(counts[ci][B][k]["x"]) for ci in range(6)]
            hits_u = sum(hu_by_curve)
            hits_x = sum(hx_by_curve)
            ratio = (hits_u / hits_x) if hits_x > 0 else None
            pred = math.comb(3 * B, k) / math.comb(B, k)
            rel = (abs(ratio - pred) / pred) if ratio is not None else None
            sum_inv_r = sum(1.0 / c["r"] for c in curves)
            exp_fx = NTARG * (2 ** k) * math.comb(B, k) * sum_inv_r
            exp_fu = NTARG * (2 ** k) * math.comb(3 * B, k) * sum_inv_r
            seed_cb = 7406 + 100 * k + B
            ci_curve = curve_paired_bootstrap(hu_by_curve, hx_by_curve, seed_cb)
            ver = 0
            fails = 0
            triv = 0
            rep = 0
            for ci in range(6):
                st = counts[ci][B][k]["stats"]
                ver += st["x"]["verifications"] + st["u"]["verifications"]
                fails += st["x"]["failed"] + st["u"]["failed"]
                triv += st["x"]["trivial"] + st["u"]["trivial"]
                rep += st["x"]["repeated_rejected"] + st["u"]["repeated_rejected"]
            cells.append({
                "k": k,
                "B": B,
                "hits_Fx": hits_x,
                "hits_Fu": hits_u,
                "ratio": round(ratio, 6) if ratio is not None else None,
                "prediction": round(pred, 6),
                "prediction_num": math.comb(3 * B, k),
                "prediction_den": math.comb(B, k),
                "relative_error": round(rel, 6) if rel is not None else None,
                "expected_Fx_uniform": round(exp_fx, 3),
                "expected_Fu_uniform": round(exp_fu, 3),
                "within_15pct": (rel is not None and rel <= 0.15),
                "differs_over_25pct": (rel is not None and rel > 0.25),
                "curve_paired_bootstrap_95ci": [round(v, 6) for v in ci_curve] if ci_curve else None,
                "verifications": ver,
                "failed_hits": fails,
                "trivial_cancellations": triv,
                "repeated_x_candidates_rejected": rep,
            })

    if global_failed > 0:
        verdict = "refutes"
    elif all(c["within_15pct"] for c in cells):
        verdict = "supports"
    elif any(c["differs_over_25pct"] for c in cells):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    runtime = time.time() - t0
    result = {
        "ok": True,
        "task": "T-7406",
        "seed": SEED,
        "curves": 6,
        "curve_bits": BITS,
        "B_values": BS,
        "targets_per_curve": NTARG,
        "cells": cells,
        "per_curve": all_per_curve,
        "total_verifications": global_verifications,
        "total_failed_hits": global_failed,
        "total_trivial_cancellations": global_trivial,
        "total_repeated_x_candidates_rejected": global_repeated,
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
        "runtime_s": round(runtime, 3),
    }
    print("T-7406 summary")
    print("verdict:", verdict, "runtime_s:", round(runtime, 3))
    print("k B  hits_Fx hits_Fu ratio prediction rel_err curveCI")
    for c in cells:
        print(c["k"], c["B"], c["hits_Fx"], c["hits_Fu"], c["ratio"],
              c["prediction"], c["relative_error"],
              c["curve_paired_bootstrap_95ci"])
    print("failed_hits:", global_failed, "trivial:", global_trivial)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))
    return result


if __name__ == "__main__":
    main()
