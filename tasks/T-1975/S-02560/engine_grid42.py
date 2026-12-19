#!/usr/bin/env python3
"""T-1975 (R58 / R4.1) fresh Python engine: folded (A=2 negation-class) distinguished-point
walk on certified j=0 curves, and the pre-registered 42-bit out-of-sample grid.

Written from scratch by guest worker deepseek-v4-1-flash-w02-7395. No code from any other
agent's submission was read or executed; all arithmetic below is plain modular arithmetic.

Subcommands:
  selftest                 small-prime end-to-end checks (recovery, pairing, determinism)
  grid --out rows.jsonl    run the pre-registered 8 cells x 400 solves (multiprocessing)
"""
import sys, os, json, time, random, hashlib, math, argparse
from multiprocessing import Pool

# ---------------------------------------------------------------- 64-bit helpers
M64 = (1 << 64) - 1
MULT = 0x9E3779B97F4A7C15
HALF64 = 0xBF58476D1CE4E5B9


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # deterministic for n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p):
    """Affine addition on y^2 = x^3 + b (a = 0). None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p)
        k >>= 1
        if k:
            A = ec_add(A, A, p)
    return R


def sqrt_mod(a, p):
    # Tonelli-Shanks (curves have p = 1 mod 4, since p = 5 mod 12 is forced by r odd)
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


# ---------------------------------------------------------------- curve generation
def find_curves(bits=42, ncurves=20):
    """Deterministic list of certified j=0 curves: p = 2^bits - c prime with p = 2 mod 3
    (so p = 5 mod 12 because r = (p+1)/6 must be an odd prime), r = (p+1)/6 prime,
    curve y^2 = x^3 + b, P = [6]R of order r. For p = 2 mod 3 the map x -> x^3 is a
    bijection on F_p, so #E = p + 1 = 6r."""
    out = []
    c = 1
    while len(out) < ncurves:
        p = (1 << bits) - c
        c += 1
        if p.bit_length() != bits or p % 12 != 5:
            continue
        if not is_prime(p):
            continue
        r = (p + 1) // 6
        if not is_prime(r):
            continue
        idx = len(out)
        b = 2 + idx
        p_ok = False
        for attempt in range(200):
            seed = int(hashlib.sha256(("T1975|curve|%d|%d|%d" % (bits, idx, attempt)).encode()).hexdigest()[:16], 16)
            rng = random.Random(seed)
            x = rng.randrange(p)
            rhs = (x * x % p * x + b) % p
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            R = (x, y)
            P = ec_mul(6, R, p)
            if P is None:
                continue
            if ec_mul(r, P, p) is not None:
                continue
            p_ok = True
            break
        if not p_ok:
            raise RuntimeError("could not build point on curve %d" % idx)
        out.append({"idx": idx, "bits": bits, "p": p, "b": b, "r": r, "P": [P[0], P[1]],
                    "cofactor": 6, "order_cert": "r prime, r | p+1, [r]P = O, r > 4*sqrt(p)"})
    return out


def target_point(curve, tidx):
    r = curve["r"]
    p = curve["p"]
    seed = int(hashlib.sha256(("T1975|target|%d|%d" % (curve["idx"], tidx)).encode()).hexdigest()[:16], 16)
    k = 1 + seed % (r - 1)
    P = (curve["P"][0], curve["P"][1])
    Q = ec_mul(k, P, p)
    return k, Q


# ---------------------------------------------------------------- solve one instance
def solve_instance(curve, tidx, J, DB, escape, w=96, trail_cap_mult=64, censor_mult=150.0):
    """One paired instance (curve, target tidx) in one cell (J, DB, escape).
    Returns a dict with additions (work summed over all w walkers), solved flag, verification
    flag, escape/dp/cap counters. Seed depends only on (curve, target, J, DB), shared across
    escape arms as in the cited paired design."""
    p = curve["p"]
    bcoef = curve["b"]
    r = curve["r"]
    P = (curve["P"][0], curve["P"][1])
    kplant, Q = target_point(curve, tidx)
    # Negation-class jump table: J random jump orbits G_0..G_{J-1}, each closed under the
    # unit -1, so the entry space has N = A*J = 2*J entries, entry e < J is +G_e and entry
    # J + e is -G_e. Partner (the cancelling entry) of e is e XOR J. A natural draw uniform
    # over the N entries hits the partner of the previously applied entry with probability
    # 1/N = 1/(A*J), the 2-cycle escape hazard derived and measured in S-02180/S-02203/S-02514.
    N = 2 * J
    logN = N.bit_length() - 1
    assert (1 << logN) == N
    shift = 64 - logN
    dbmask = (1 << DB) - 1
    halfp = (p - 1) // 2
    det = (escape == "det")
    cval = math.sqrt(math.pi / 4.0)
    xval = (1 << DB) / (2.0 * J)
    gval = 1.0 if det else math.sqrt(1.0 + xval)
    censor_cap = int(censor_mult * cval * math.sqrt(r) * gval)

    base_seed = int(hashlib.sha256(("T1975|v1|%d|%d|%d|%d" % (curve["idx"], tidx, J, DB)).encode()).hexdigest()[:16], 16)
    rng0 = random.Random(base_seed)
    # jump table over the N = 2J entries: entry e < J is G_e = [ja_e]P + [jb_e]Q,
    # entry J + e is -G_e
    ex = [0] * N
    ey = [0] * N
    ea = [0] * N
    eb = [0] * N
    for i in range(J):
        ja = 1 + rng0.getrandbits(64) % (r - 1)
        jb = 1 + rng0.getrandbits(64) % (r - 1)
        G = ec_add(ec_mul(ja, P, p), ec_mul(jb, Q, p), p)
        while G is None:
            ja = 1 + rng0.getrandbits(64) % (r - 1)
            jb = 1 + rng0.getrandbits(64) % (r - 1)
            G = ec_add(ec_mul(ja, P, p), ec_mul(jb, Q, p), p)
        ex[i] = G[0]
        ey[i] = G[1]
        ea[i] = ja
        eb[i] = jb
        ex[J + i] = G[0]
        ey[J + i] = p - G[1]
        ea[J + i] = (r - ja) % r
        eb[J + i] = (r - jb) % r
    salt = rng0.getrandbits(64)
    # one independent stream per walker: starts and random escapes come from it
    wrng = [random.Random(rng0.getrandbits(64)) for _ in range(w)]
    xs = [0] * w
    ys = [0] * w
    aas = [0] * w
    bbs = [0] * w
    prev_e = [-1] * w
    prev_flip = [False] * w
    tlen = [0] * w

    def fresh_start(k):
        rk = wrng[k]
        while True:
            a0 = rk.getrandbits(64) % r
            b0 = rk.getrandbits(64) % r
            W = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
            if W is not None:
                Wc = (W[0], W[1])
                if Wc[1] > halfp:
                    Wc = (Wc[0], p - Wc[1])
                    a0 = (r - a0) % r
                    b0 = (r - b0) % r
                xs[k] = Wc[0]
                ys[k] = Wc[1]
                aas[k] = a0
                bbs[k] = b0
                prev_e[k] = -1
                prev_flip[k] = False
                tlen[k] = 0
                return

    for k in range(w):
        fresh_start(k)

    dp = {}
    total = 0
    escapes = 0
    dps = 0
    specials = 0
    capped = 0
    trail_cap = trail_cap_mult << DB
    t0 = time.perf_counter()

    while True:
        for k in range(w):
            x = xs[k]; y = ys[k]; a = aas[k]; bb = bbs[k]
            enat = (((x ^ salt) * MULT) & M64) >> shift
            # Closing partner of the previously applied jump e_prev: if that step did not
            # flip the canonical sign, the cancelling entry is (-G) = e_prev XOR J; if it
            # did flip the sign, the returning entry is +G itself = e_prev. Either way a
            # uniform natural draw hits the partner with probability 1/(2J) = 1/(A*J).
            if enat == (prev_e[k] if prev_flip[k] else (prev_e[k] ^ J)):
                # partner drawn naturally: the class returns to the class two steps back
                escapes += 1
                if det:
                    e = (enat + 1) & (N - 1)
                else:
                    rk = wrng[k]
                    rv = rk.getrandbits(64) % (N - 1)
                    e = rv + 1 if rv >= enat else rv
            else:
                e = enat
            prev_e[k] = e
            xj = ex[e]; yj = ey[e]; ja = ea[e]; jb = eb[e]
            if x == xj:
                if y == yj:
                    lam = (3 * x * x) * pow(2 * y, -1, p) % p
                    x3 = (lam * lam - 2 * x) % p
                    y3 = (lam * (x - x3) - y) % p
                    a3 = (2 * a + ja) % r
                    b3 = (2 * bb + jb) % r
                else:
                    # P + G_j = O: restart this walker
                    specials += 1
                    fresh_start(k)
                    continue
            else:
                lam = (yj - y) * pow(xj - x, -1, p) % p
                x3 = (lam * lam - x - xj) % p
                y3 = (lam * (x - x3) - y) % p
                a3 = (a + ja) % r
                b3 = (bb + jb) % r
            if y3 > halfp:
                flip = True
                y3 = p - y3
                a3 = (r - a3) % r
                b3 = (r - b3) % r
            else:
                flip = False
            total += 1
            tlen[k] += 1
            if (x3 & dbmask) == 0:
                dps += 1
                prev = dp.get(x3)
                if prev is None:
                    dp[x3] = (a3, b3)
                    fresh_start(k)
                else:
                    a2, b2 = prev
                    den = (b2 - b3) % r
                    if den:
                        kk = (a3 - a2) * pow(den, -1, r) % r
                        if ec_mul(kk, P, p) == Q:
                            return {"adds": total, "solved": True, "ok": (kk == kplant),
                                    "escapes": escapes, "dps": dps, "specials": specials,
                                    "capped": capped, "censored": False,
                                    "secs": time.perf_counter() - t0}
                    fresh_start(k)
            else:
                xs[k] = x3; ys[k] = y3; aas[k] = a3; bbs[k] = b3
                prev_flip[k] = flip
                if tlen[k] > trail_cap:
                    capped += 1
                    fresh_start(k)
        if total > censor_cap:
            return {"adds": total, "solved": False, "ok": False, "escapes": escapes, "dps": dps,
                    "specials": specials, "capped": capped, "censored": True,
                    "secs": time.perf_counter() - t0}


# ---------------------------------------------------------------- multiprocessing glue
_G = {}


def _init(curves, cells, w):
    _G["curves"] = curves
    _G["cells"] = cells
    _G["w"] = w


def _job(task):
    ci, vi, ti = task
    curve = _G["curves"][ci]
    J, DB, esc = _G["cells"][vi]
    res = solve_instance(curve, ti, J, DB, esc, w=_G["w"])
    res.update({"cell": vi, "curve": ci, "target": ti, "J": J, "DB": DB, "escape": esc})
    return res


CELLS = [(2048, 11, "det"), (2048, 11, "rand"),
         (4096, 13, "det"), (4096, 13, "rand"),
         (2048, 14, "det"), (2048, 14, "rand"),
         (4096, 15, "det"), (4096, 15, "rand")]
NCURVES = 20
NTARGETS = 20
WALKERS = 96


def run_selftest():
    print("selftest: building tiny curves (20 bits)")
    curves = find_curves(bits=20, ncurves=3)
    for c in curves:
        r = c["r"]; p = c["p"]
        P = (c["P"][0], c["P"][1])
        assert is_prime(r) and 6 * r == p + 1 and p % 12 == 5
        assert ec_mul(r, P, p) is None and ec_mul(1, P, p) == P
        k, Q = target_point(c, 0)
        assert ec_mul(k, P, p) == Q
        # affine add consistency: [a]P + [b]P == [a+b]P
        a1, b1 = 12345 % r, 67890 % r
        assert ec_add(ec_mul(a1, P, p), ec_mul(b1, P, p), p) == ec_mul((a1 + b1) % r, P, p)
        # doubling vs addition
        A = ec_mul(a1, P, p)
        assert ec_add(A, A, p) == ec_mul((2 * a1) % r, P, p)
    print("selftest: curve and group-law checks passed")
    allok = True
    for (J, DB, esc) in [(64, 5, "det"), (64, 5, "rand"), (128, 6, "det"), (128, 6, "rand")]:
        adds = []
        for ci in range(3):
            for ti in range(4):
                res = solve_instance(curves[ci], ti, J, DB, esc, w=8)
                ok = res["solved"] and res["ok"] and not res["censored"]
                allok = allok and ok
                adds.append(res["adds"])
        print("selftest cell J=%d DB=%d %s: n=%d all_ok=%s mean_adds=%.1f max=%d"
              % (J, DB, esc, len(adds), allok, sum(adds) / len(adds), max(adds)))
        assert allok
    # determinism: same instance twice gives identical additions
    r1 = solve_instance(curves[0], 0, 128, 6, "rand", w=8)
    r2 = solve_instance(curves[0], 0, 128, 6, "rand", w=8)
    assert r1["adds"] == r2["adds"] and r1["solved"] and r2["solved"]
    print("selftest: determinism passed; ALL OK")
    return 0


def run_grid(outpath, jobs, curves_arg=None, cells_arg=None, w=WALKERS, ncurves=NCURVES, ntargets=NTARGETS):
    curves = curves_arg if curves_arg is not None else find_curves(bits=42, ncurves=ncurves)
    cells = cells_arg if cells_arg is not None else CELLS
    tasks = []
    for vi in range(len(cells)):
        for ci in range(len(curves)):
            for ti in range(ntargets):
                tasks.append((ci, vi, ti))
    done = 0
    t0 = time.time()
    os.makedirs(os.path.dirname(os.path.abspath(outpath)), exist_ok=True)
    with open(outpath, "w", encoding="utf-8") as fout, Pool(processes=jobs, initializer=_init, initargs=(curves, cells, w)) as pool:
        for res in pool.imap_unordered(_job, tasks, chunksize=1):
            fout.write(json.dumps(res, separators=(",", ":")) + "\n")
            fout.flush()
            done += 1
            if done % 100 == 0 or done == len(tasks):
                el = time.time() - t0
                print("progress %d/%d elapsed %.1fs eta %.1fs" % (done, len(tasks), el, el * (len(tasks) - done) / done), flush=True)
    print("grid done", len(tasks), "solves in %.1fs" % (time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("selftest")
    g = sub.add_parser("grid")
    g.add_argument("--out", required=True)
    g.add_argument("--jobs", type=int, default=18)
    g.add_argument("--ncurves", type=int, default=NCURVES)
    g.add_argument("--ntargets", type=int, default=NTARGETS)
    g.add_argument("--bits", type=int, default=42)
    g.add_argument("--w", type=int, default=WALKERS)
    args = ap.parse_args()
    if args.cmd == "selftest":
        sys.exit(run_selftest())
    elif args.cmd == "grid":
        curves = find_curves(bits=args.bits, ncurves=args.ncurves)
        sys.exit(run_grid(args.out, args.jobs, curves_arg=curves, w=args.w, ncurves=args.ncurves, ntargets=args.ntargets))
    else:
        ap.print_help()
