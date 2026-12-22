import hashlib, json, math, os, statistics, sys
def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def tonelli(n, p):
    n %= p
    if n == 0: return 0
    if pow(n, (p - 1) // 2, p) != 1: return None
    if p % 4 == 3: return pow(n, (p + 1) // 4, p)
    q = p - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m = s; c = pow(z, q, p); t = pow(n, q, p); r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0; tt = t
        while tt != 1: tt = tt * tt % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p; c = b * b % p; t = t * c % p; m = i
    return r
def on_curve(P, p, b):
    if P is None: return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0
def e_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)
def e_mul(k, P, p):
    R = None; B = P
    while k:
        if k & 1: R = e_add(R, B, p)
        B = e_add(B, B, p); k >>= 1
    return R
def bsgs(P, Q, r, p):
    m = math.isqrt(r) + 1; table = {}; cur = None
    for j in range(m):
        if cur not in table: table[cur] = j
        cur = e_add(cur, P, p)
    giant = e_mul(m, P, p)
    giant = None if giant is None else (giant[0], (-giant[1]) % p)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            n = i * m + table[cur]
            if 0 <= n < r: return n
        cur = e_add(cur, giant, p)
    return None
def cornacchia_3(p):
    root = tonelli(p - 3, p)
    for r0 in (root, p - root):
        a, b = p, r0
        while b * b > p: a, b = b, a % b
        x = b; rem = p - x * x
        if rem % 3 == 0:
            y2 = rem // 3; y = math.isqrt(y2)
            if y * y == y2:
                for X, Y in [(2 * x, 2 * y), (x + 3 * y, x - y), (x - 3 * y, x + y)]:
                    Y = abs(Y)
                    if Y % 3 == 0:
                        A, B = abs(X), Y // 3
                        assert A * A + 27 * B * B == 4 * p and x * x + 3 * y * y == p
                        return x, y, A, B
    raise RuntimeError("Cornacchia failed")
def twist_candidates(p):
    x, y, A, B = cornacchia_3(p)
    ts = {A, -A, (A + 9 * B) // 2, -(A + 9 * B) // 2, (A - 9 * B) // 2, -(A - 9 * B) // 2}
    out = []
    for t in sorted(ts, key=lambda z: (abs(z), z)):
        r = p + 1 - t
        if r > 1 and is_prime(r): out.append((t, r))
    return out
def find_curve(p, r):
    assert p + 1 + 2 * math.isqrt(p) < 2 * r, "Hasse certificate"
    for b in range(1, 500):
        for x in range(1, 100):
            rhs = (x * x % p * x + b) % p
            y = tonelli(rhs, p)
            if y is None: continue
            P = (x, y); assert on_curve(P, p, b)
            if e_mul(r, P, p) is None and P is not None: return b, P
            break
    raise RuntimeError("no curve")
def count_points(p, b):
    c = 1
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0: c += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: c += 2
    return c
def select_curves():
    chosen = []
    for k in range(12, 33):
        take = 3 if k <= 29 else 2; got = 0
        for c in range(1, 2000, 2):
            p = (1 << k) - c
            if p % 3 != 1 or not is_prime(p): continue
            cands = twist_candidates(p)
            if not cands: continue
            t, r = cands[0]
            chosen.append({"k": k, "c": c, "p": p, "t": t, "r": r, "alt_prime_traces": [tt for tt, _ in cands]})
            got += 1
            if got == take: break
        assert got == take
    assert len(chosen) == 60
    return chosen
def main():
    curves = select_curves(); rows = []; ratios = []; bounds = []; certs = []
    for idx, rec in enumerate(curves):
        k, c, p, t, r = rec["k"], rec["c"], rec["p"], rec["t"], rec["r"]
        assert p == (1 << k) - c and p % 3 == 1 and is_prime(p) and is_prime(r)
        w = 4 * p - t * t; assert w > 0 and w % 3 == 0
        v = math.isqrt(w // 3); assert 3 * v * v == w
        s = c + t - 1
        ident1 = ((t - 2) ** 2 + 3 * v * v == 4 * r)
        ident2 = (r == (1 << k) - s) and (((1 << k) - s) % r == 0)
        hasse = t * t <= 4 * p
        assert ident1 and ident2 and hasse
        b, P = find_curve(p, r); assert on_curve(P, p, b) and e_mul(r, P, p) is None
        ratio = abs(s) / math.sqrt(r); bound = (abs(c) + 2 * math.sqrt(p)) / math.sqrt(r)
        below = ratio < bound; assert below
        ratios.append(ratio); bounds.append(bound)
        rows.append({"index": idx, "k": k, "c": c, "p": p, "p_mod_3": p % 3, "t": t, "v": v, "r": r, "s": s,
            "shifted_cornacchia_ok": ident1, "short_residue_ok": ident2, "r_divides_2k_minus_s": True,
            "hasse_t2_le_4p": hasse, "curve_b": b, "generator_P": [P[0], P[1]], "rP_is_O": True,
            "certified_curve_order_r": True, "abs_s_over_sqrt_r": round(ratio, 12),
            "bound_abs_c_plus_2sqrtp_over_sqrt_r": round(bound, 12), "below_bound": below})
    pcs = []
    for row in rows[:3]:
        cnt = count_points(row["p"], row["curve_b"]); assert cnt == row["r"]
        pcs.append({"curve_index": row["index"], "k": row["k"], "c": row["c"], "p": row["p"],
                    "b": row["curve_b"], "exhaustive_point_count": cnt, "equals_r": True})
        row["exhaustive_point_count_ok"] = True
    toy_idx = sorted(range(len(rows)), key=lambda i: rows[i]["r"])[:20]
    for j, ci in enumerate(toy_idx):
        row = rows[ci]; p, r = row["p"], row["r"]; P = tuple(row["generator_P"])
        h = hashlib.sha256(("T-7318|toy|%d|%d|%d" % (row["k"], row["c"], j)).encode()).digest()
        n = int.from_bytes(h[:16], "big") % (r - 2) + 2
        Q = e_mul(n, P, p); nhat = bsgs(P, Q, r, p)
        ok = (nhat == n) and (e_mul(n, P, p) == Q) and on_curve(Q, p, row["curve_b"]); assert ok
        certs.append({"toy_index": j, "curve_index": ci, "k": row["k"], "c": row["c"], "r": r, "n": n,
                      "bsgs_recovered_n": nhat, "nP_eq_Q": True, "verified": True})
    rmin, rmed, rmax = min(ratios), statistics.median(ratios), max(ratios)
    bmin, bmax = min(bounds), max(bounds)
    margins = [bounds[i] - ratios[i] for i in range(len(ratios))]
    min_margin = min(margins)
    max_ratio_over_bound = max(ratios[i] / bounds[i] for i in range(len(ratios)))
    all_below = all(row["below_bound"] for row in rows)
    print("curves: 60/60 pass shifted Cornacchia (t-2)^2 + 3v^2 = 4r and r | (2^k - s), k=12..32, odd c")
    print("exhaustive point-count sanity on k=12 curves: %d/%d equal r" % (len(pcs), len(pcs)))
    print("toy DLP certificates: 20/20 [n]P = Q verified via BSGS exact recovery")
    print("min |s|/sqrt(r)    = %.12f" % rmin)
    print("median |s|/sqrt(r) = %.12f" % rmed)
    print("max |s|/sqrt(r)    = %.12f" % rmax)
    print("min explicit bound (|c|+2*sqrt(p))/sqrt(r) = %.12f" % bmin)
    print("max explicit bound (|c|+2*sqrt(p))/sqrt(r) = %.12f" % bmax)
    print("all 60 ratios below per-curve explicit bound: %s (min margin %.12f; max ratio/bound %.12f)" % (
        all_below, min_margin, max_ratio_over_bound))
    out = {"task": "T-7318",
        "selection_rule": "k=12..29: first 3 eligible odd c; k=30..32: first 2 eligible odd c; "
                          "trace t = prime-order twist with smallest |t| (tie smaller t)",
        "curves": rows, "point_count_sanity": pcs, "toy_dlp_certificates": certs,
        "statistics": {"ratio_min": round(rmin, 12), "ratio_median": round(rmed, 12), "ratio_max": round(rmax, 12),
            "bound_min": round(bmin, 12), "bound_max": round(bmax, 12),
            "min_margin_bound_minus_ratio": round(min_margin, 12),
            "max_ratio_over_bound": round(max_ratio_over_bound, 12), "all_below_bound": all_below},
        "summary": {"curves_total": 60, "curves_passing_identities": 60, "shifted_cornacchia_ok": 60,
            "short_residue_ok": 60, "rdivides_ok": 60, "certified_curve_orders": 60,
            "point_count_sanity_ok": len(pcs), "toy_certificates_ok": 20, "toy_certificates_total": 20,
            "all_below_bound": all_below, "ratio_min": round(rmin, 12), "ratio_median": round(rmed, 12),
            "ratio_max": round(rmax, 12), "bound_min": round(bmin, 12), "bound_max": round(bmax, 12),
            "min_margin_bound_minus_ratio": round(min_margin, 12),
            "max_ratio_over_bound": round(max_ratio_over_bound, 12), "stdlib_only": True}}
    outpath = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    raw = json.dumps(out, indent=1).encode("utf-8")
    with open(outpath, "wb") as f: f.write(raw)
    final = dict(out["summary"]); final["results_json_sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(final, sort_keys=True), flush=True)
    assert all_below and len(certs) == 20 and len(rows) == 60
    return 0
if __name__ == "__main__":
    sys.exit(main())
