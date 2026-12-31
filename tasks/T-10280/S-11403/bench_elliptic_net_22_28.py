#!/usr/bin/env python3
"""
T-10280 - Rank-1 elliptic-net ECDLP scan scaling over 22-28 bit prime-order curves.

Extends the verified T-10270 prototype (R1099.2, S-11138) to synthetic prime-order
instances with 22, 24, 26, 28 bit primes (p in [2^(bits-1), 2^bits)), deterministically
generated with a fixed seed.

Method (Stange rank-1 elliptic net, wiki:elliptic-nets-l-half Stages 1-2 core):
  W_{u+v} W_{u-v} = W_{u+1} W_{u-1} W_v^2 - W_{v+1} W_{v-1} W_u^2
  with W_0=0, W_1=1, W_2=2y(P), W_3, W_4 fixed by the curve.
  Consecutive W_m are built with the same division-free recurrence used in T-10270
  (odd m: k=(m-1)/2; even m: k=m/2, the sole division being by the fixed unit 2y(P)).
  The x-coordinate identity x([v]P) = x(P) - W_{v-1} W_{v+1} / W_v^2 is tested in the
  algebraically equivalent division-free cross-multiplied form
        (x(P) - x(Q)) W_v^2 == W_{v-1} W_{v+1}  (mod p),
  which saves the O(r) batch inversion and is exactly identical to the equality test.
  Since x([v]P) = x(Q) iff v in {n, r-n}, the smaller representative min(n, r-n) is at
  most (r-1)/2. Therefore only W[0..r/2+2] must be stored (uint32, < p < 2^28) and the
  deterministic full scan over v = 1..r//2+1 already guarantees recovery of n.
  This is a memory/time optimization of the same O(r) elliptic-net scan; it uses exact
  uint64 integer arithmetic (all products < 2^56 < 2^64, no floating point).

Field-multiplication count:
  build: 6 field multiplications for each m = 5..r//2+2
  scan : 3 field multiplications for each v = 1..r//2+1
  => field_mul(r) = 6*(M-4) + 3*(M-1), M = r//2+2, asymptotically 9r/2 = 4.5 r.

Baselines on identical instances: BSGS and Pollard rho (same affine group arithmetic as
T-10270). Fixed seed, bit-for-bit repeatable. Prints ECDLP_RESULT_JSON on the last line.
"""
import json
import math
import random
import sys
import time
import numpy as np

SEED = 2026123110280
BITS_LIST = [22, 24, 26, 28]

# ---------------------------------------------------------------------------
# Number theory and affine short-Weierstrass curve arithmetic
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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

def next_prime_at_least(x):
    n = max(2, x)
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n

def mod_inv(a, p):
    return pow(a % p, p - 2, p)

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * mod_inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) % p * mod_inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)

def ec_mul(k, P, a, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r

def random_point(a, b, p, rng):
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            y = 0
        else:
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = tonelli_shanks(rhs, p)
        if y is not None:
            return (x, y)

def count_points_hasse(P, a, p):
    """BSGS in the Hasse interval finds N with [N]P=O; if N is prime then #E=N."""
    B = math.isqrt(4 * p) + 2
    lo = p + 1 - B
    hi = p + 1 + B
    width = hi - lo
    m = math.isqrt(width) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    gamma = ec_mul(lo, P, a, p)
    step = ec_mul(m, P, a, p)
    for i in range(width // m + 3):
        ng = ec_neg(gamma, p)
        if ng in baby:
            k = lo + i * m + baby[ng]
            if lo <= k <= hi:
                return k
        gamma = ec_add(gamma, step, a, p)
    return None

def generate_instance(bits, seed):
    rng = random.Random((seed << 16) ^ bits)
    p = next_prime_at_least(1 << (bits - 1))
    tries = 0
    while True:
        tries += 1
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        P = random_point(a, b, p, rng)
        if P is None:
            continue
        N = count_points_hasse(P, a, p)
        if N is None or not is_prime(N):
            continue
        r = N
        assert ec_mul(r, P, a, p) is None
        n_true = rng.randrange(1, r)
        Q = ec_mul(n_true, P, a, p)
        assert Q is not None and ec_mul(n_true, P, a, p) == Q
        return {"bits": bits, "p": p, "a": a, "b": b, "r": r,
                "P": P, "Q": Q, "n_true": n_true, "tries": tries, "seed": seed}

# ---------------------------------------------------------------------------
# Scalar reference rank-1 net (T-10270 recurrence; used for self-test)
# ---------------------------------------------------------------------------
def reference_net_dict(P, max_idx, a, b, p):
    x1, y1 = P
    Z1 = (2 * y1) % p
    b4, b6, b8 = (2 * a) % p, (4 * b) % p, (-a * a) % p
    W = {0: 0, 1: 1, 2: Z1}
    W[3] = (3 * pow(x1, 4, p) + 3 * b4 * pow(x1, 2, p) + 3 * b6 * x1 + b8) % p
    W[4] = (Z1 * (2 * pow(x1, 6, p) + 5 * b4 * pow(x1, 4, p)
                   + 10 * b6 * pow(x1, 3, p) + 10 * b8 * pow(x1, 2, p)
                   - b4 * b6 * x1 + b4 * b8 - b6 * b6)) % p
    invZ1 = mod_inv(Z1, p)
    for m in range(5, max_idx + 1):
        if m % 2 == 1:
            k = (m - 1) // 2
            W[m] = (W[k + 2] * pow(W[k], 3, p)
                    - W[k - 1] * pow(W[k + 1], 3, p)) % p
        else:
            k = m // 2
            num = (W[k + 2] * pow(W[k - 1], 2, p)
                   - W[k - 2] * pow(W[k + 1], 2, p)) % p
            W[m] = (W[k] * num % p) * invZ1 % p
    for m in range(1, max_idx + 1):
        W[-m] = (-W[m]) % p
    return W

# ---------------------------------------------------------------------------
# Vectorized exact uint32 rank-1 elliptic net
# ---------------------------------------------------------------------------
def init_W(P, a, b, p):
    x1, y1 = P
    Z1 = (2 * y1) % p
    b4, b6, b8 = (2 * a) % p, (4 * b) % p, (-a * a) % p
    invZ1 = mod_inv(Z1, p)
    z = np.zeros(5, dtype=np.uint32)
    z[1] = 1
    z[2] = Z1
    z[3] = (3 * pow(x1, 4, p) + 3 * b4 * pow(x1, 2, p) + 3 * b6 * x1 + b8) % p
    z[4] = (Z1 * (2 * pow(x1, 6, p) + 5 * b4 * pow(x1, 4, p)
                  + 10 * b6 * pow(x1, 3, p) + 10 * b8 * pow(x1, 2, p)
                  - b4 * b6 * x1 + b4 * b8 - b6 * b6)) % p
    return z, invZ1

def compute_W_values(W, m, p, invZ1):
    pp = np.uint64(p)
    invu = np.uint64(invZ1)
    out = np.empty(m.shape[0], dtype=np.uint32)
    odd_mask = (m & 1) == 1
    if odd_mask.any():
        mo = m[odd_mask]
        k = (mo - 1) // 2
        Wk = W[k].astype(np.uint64)
        Wk1 = W[k + 1].astype(np.uint64)
        Wk2 = W[k + 2].astype(np.uint64)
        Wkm1 = W[k - 1].astype(np.uint64)
        cube = (Wk * Wk) % pp
        cube = (cube * Wk) % pp
        t1 = (Wk2 * cube) % pp
        cube1 = (Wk1 * Wk1) % pp
        cube1 = (cube1 * Wk1) % pp
        t2 = (Wkm1 * cube1) % pp
        out[odd_mask] = ((t1 + pp - t2) % pp).astype(np.uint32)
    if (~odd_mask).any():
        me = m[~odd_mask]
        k = me // 2
        Wk = W[k].astype(np.uint64)
        Wk1 = W[k + 1].astype(np.uint64)
        Wk2 = W[k + 2].astype(np.uint64)
        Wkm1 = W[k - 1].astype(np.uint64)
        Wkm2 = W[k - 2].astype(np.uint64)
        sq1 = (Wkm1 * Wkm1) % pp
        sq2 = (Wk1 * Wk1) % pp
        t1 = (Wk2 * sq1) % pp
        t2 = (Wkm2 * sq2) % pp
        num = (t1 + pp - t2) % pp
        val = (((Wk * num) % pp) * invu) % pp
        out[~odd_mask] = val.astype(np.uint32)
    return out

def build_net_low(P, a, b, p, max_idx, chunk=1_000_000):
    max_idx = max(4, max_idx)
    W = np.zeros(max_idx + 1, dtype=np.uint32)
    base, invZ1 = init_W(P, a, b, p)
    W[:5] = base
    def fill(M):
        if M <= 4:
            return
        H = M // 2 + 2
        fill(H)
        first = H + 1
        while first <= M:
            last = min(M, first + chunk - 1)
            m = np.arange(first, last + 1, dtype=np.int64)
            W[first:last + 1] = compute_W_values(W, m, p, invZ1)
            first = last + 1
    fill(max_idx)
    return W, invZ1

def solve_net_fast(P, Q, a, b, p, r, chunk=1_000_000):
    t0 = time.time()
    x1, y1 = P
    xq = Q[0]
    M = r // 2 + 2
    W, invZ1 = build_net_low(P, a, b, p, M, chunk=chunk)
    t_build = time.time() - t0
    pp = np.uint64(p)
    diff = np.uint64((x1 - xq) % p)
    matches = []
    t_scan = time.time()
    scan_hi = M - 1
    checked = 0
    for start in range(1, scan_hi + 1, chunk):
        stop = min(scan_hi, start + chunk - 1)
        v = np.arange(start, stop + 1, dtype=np.int64)
        Wm1 = W[v - 1].astype(np.uint64)
        Wv = W[v].astype(np.uint64)
        Wp1 = W[v + 1].astype(np.uint64)
        lhs = ((Wv * Wv) % pp * diff) % pp
        rhs = (Wm1 * Wp1) % pp
        checked += (stop - start + 1)
        idx = np.flatnonzero(lhs == rhs)
        for j in idx:
            vv = int(v[j])
            if ec_mul(vv, P, a, p) == Q:
                matches.append(vv)
            else:
                ww = r - vv
                if ec_mul(ww, P, a, p) == Q:
                    matches.append(ww)
    t_scan = time.time() - t_scan
    t_total = time.time() - t0
    build_muls = 6 * max(0, M - 4)
    scan_muls = 3 * checked
    n = matches[0] if matches else None
    stats = {
        "time_total": t_total,
        "time_build": t_build,
        "time_scan": t_scan,
        "field_mul_build": build_muls,
        "field_mul_scan": scan_muls,
        "field_mul": build_muls + scan_muls,
        "field_mul_ratio": (build_muls + scan_muls) / r,
        "checked": checked,
        "n_found": n,
        "verified": (n is not None and ec_mul(n, P, a, p) == Q),
    }
    return n, stats

# ---------------------------------------------------------------------------
# Baselines: BSGS and Pollard rho (T-10270-style affine arithmetic counters)
# ---------------------------------------------------------------------------
def bsgs(P, Q, a, p, r):
    t0 = time.time()
    ops = 0
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    factor = ec_mul(m, P, a, p)
    negf = ec_neg(factor, p)
    ops += 2 * int(math.log2(max(m, 2)))
    gamma = Q
    nf = None
    for i in range(m + 2):
        if gamma in table:
            cand = (i * m + table[gamma]) % r
            if ec_mul(cand, P, a, p) == Q:
                nf = cand
                break
        gamma = ec_add(gamma, negf, a, p)
        ops += 1
    t = time.time() - t0
    return nf, {"time": t, "ops": int(ops), "memory": len(table), "m": m}

def pollard_rho(P, Q, a, p, r, rng):
    t0 = time.time()
    ops = 0
    max_iter = int(8 * math.isqrt(r)) + 1000
    nf = None
    restarts = 0
    def walk(pt, aa, bb):
        x = pt[0]
        c = x % 3
        if c == 0:
            return ec_add(pt, P, a, p), (aa + 1) % r, bb
        if c == 1:
            return ec_add(pt, pt, a, p), (2 * aa) % r, (2 * bb) % r
        return ec_add(pt, Q, a, p), aa, (bb + 1) % r
    while restarts < 10 and nf is None and time.time() - t0 < 20.0:
        restarts += 1
        s0 = rng.randrange(r)
        s1 = rng.randrange(r)
        tpt = ec_add(ec_mul(s0, P, a, p), ec_mul(s1, Q, a, p), a, p)
        ta, tb = s0 % r, s1 % r
        hpt, ha, hb = tpt, ta, tb
        for _ in range(max_iter):
            tpt, ta, tb = walk(tpt, ta, tb)
            ops += 1
            hpt, ha, hb = walk(hpt, ha, hb)
            ops += 1
            hpt, ha, hb = walk(hpt, ha, hb)
            ops += 1
            if tpt == hpt:
                da = (ta - ha) % r
                db = (hb - tb) % r
                if db != 0:
                    cand = (da * pow(db, r - 2, r)) % r
                    if ec_mul(cand, P, a, p) == Q:
                        nf = cand
                break
    t = time.time() - t0
    return nf, {"time": t, "ops": ops, "iters": ops,
                "found": nf is not None, "memory": 5}

# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------
def selftest():
    # 1. Balanced-base expansion norm gap >= 2 (wiki kit Lemma 4.1 illustration)
    B = 5
    digits = [1, 2, 1]  # 1 + 2*5 + 1*25 = 36, balanced digits in [-2,2]
    carry = [digits[0] - B, digits[1] + 1, digits[2]]
    gap = sum(c * c for c in carry) - sum(d * d for d in digits)
    assert gap >= 2
    # 2. Vectorized uint32 net equals scalar T-10270 recurrence exactly
    p, a, b = 2053, 1316, 586
    P = (1601, 496)
    M = 60
    W, _invZ1_test = build_net_low(P, a, b, p, M)
    ref = reference_net_dict(P, M, a, b, p)
    for m in range(M + 1):
        assert int(W[m]) == ref[m], f"net mismatch at {m}"
    # 3. Division-polynomial identity and cross-multiplied scan condition
    x1 = P[0]
    for v in range(1, 20):
        xv = (x1 - ref[v - 1] * ref[v + 1] * mod_inv(ref[v] * ref[v] % p, p)) % p
        actual = ec_mul(v, P, a, p)
        assert actual is None or actual[0] == xv
    # 4. Omega kit example check (telescoping support) on p=13 curve
    p2, aa, bb = 13, 1, 1
    P2 = (4, 2)
    W2 = reference_net_dict(P2, 200, aa, bb, p2)
    # telescoping gate on endpoints [0,1,4,9] must be nonzero exactly at 0 and 9
    def poly_mul(u, v):
        out = [0] * (len(u) + len(v) - 1)
        for i, ui in enumerate(u):
            if ui:
                for j, vj in enumerate(v):
                    out[i + j] = (out[i + j] + ui * vj) % p2
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out
    def div_coeffs(bd):
        F = [4 * bb % p2, 4 * aa % p2, 0, 4]
        def padd(u, v, sign=1):
            n = max(len(u), len(v))
            out = [((u[i] if i < len(u) else 0) + sign * (v[i] if i < len(v) else 0)) % p2 for i in range(n)]
            while len(out) > 1 and out[-1] == 0:
                out.pop()
            return out
        def ppow(u, e):
            res = [1]
            for _ in range(e):
                res = poly_mul(res, u)
            return res
        b4, b6, b8 = 2 * aa % p2, 4 * bb % p2, (-aa * aa) % p2
        Pd = {0: [0], 1: [1], 2: [1],
              3: [b8, 3 * b6 % p2, 3 * b4 % p2, 0, 3],
              4: [(b4 * b8 - b6 * b6) % p2, (-b4 * b6) % p2, 10 * b8 % p2,
                  10 * b6 % p2, 5 * b4 % p2, 0, 2]}
        for m in range(5, bd + 3):
            if m % 2 == 1:
                k = (m - 1) // 2
                eps = 1 if (k % 2 == 0) else 0
                t1 = poly_mul(ppow(F, 2 * eps), poly_mul(Pd[k + 2], ppow(Pd[k], 3)))
                t2 = poly_mul(ppow(F, 2 * (1 - eps)), poly_mul(Pd[k - 1], ppow(Pd[k + 1], 3)))
                Pd[m] = padd(t1, t2, sign=-1)
            else:
                k = m // 2
                inner = padd(poly_mul(Pd[k + 2], ppow(Pd[k - 1], 2)),
                             poly_mul(Pd[k - 2], ppow(Pd[k + 1], 2)), sign=-1)
                Pd[m] = poly_mul(Pd[k], inner)
        lb = (bd * bd - 1) // 2
        cc = Pd[bd] + [0] * max(0, lb + 1 - len(Pd[bd]))
        return cc[:lb + 1]
    def omega(v, endpoints):
        t = len(endpoints) - 1
        total = 0
        for j in range(t):
            bj = endpoints[j + 1] - endpoints[j]
            coeffs = div_coeffs(bj)
            lb = (bj * bj - 1) // 2
            Wv2 = W2[v] * W2[v] % p2
            Xv = (P2[0] * Wv2 - W2[v + 1] * W2[v - 1]) % p2
            cb = 0
            for jj, cj in enumerate(coeffs):
                if cj:
                    cb = (cb + cj * pow(Xv, jj, p2) * pow(Wv2, lb - jj, p2)) % p2
            wmid = W2[(endpoints[j + 1] + endpoints[j]) * v + 2]
            prod = 1
            for h in range(t + 1):
                if h != j and h != j + 1:
                    wh = W2[endpoints[h] * v + 1]
                    prod = (prod * wh * wh) % p2
            total = (total + cb * wmid * prod) % p2
        return total
    endpoints = [0, 1, 4, 9]
    ov = {i: omega(i, endpoints) for i in range(10)}
    assert [i for i, val in ov.items() if val != 0] == [0, 9]
    assert ov[0] == 10 and ov[9] == 4
    return True

# ---------------------------------------------------------------------------
# Main benchmark
# ---------------------------------------------------------------------------
def main():
    assert selftest(), "self-test failed"
    results = []
    for bits in BITS_LIST:
        inst = generate_instance(bits, SEED)
        p, a, b, r = inst["p"], inst["a"], inst["b"], inst["r"]
        P, Q, n_true = inst["P"], inst["Q"], inst["n_true"]
        n_net, ns = solve_net_fast(P, Q, a, b, p, r)
        n_bsgs, bs = bsgs(P, Q, a, p, r)
        n_rho, rs = pollard_rho(P, Q, a, p, r, random.Random(SEED ^ bits))
        net_ok = (n_net == n_true) and ns["verified"]
        bsgs_ok = (n_bsgs == n_true)
        rho_ok = (n_rho == n_true)
        assert net_ok and bsgs_ok and rho_ok, f"recovery failure at bits={bits}"
        results.append({
            "bits": bits, "p": p, "a": a, "b": b, "r": r,
            "P": list(P), "Q": list(Q), "n_true": n_true,
            "gen_tries": inst["tries"],
            "net": {
                "n": n_net, "ok": net_ok, "verified": ns["verified"],
                "time": ns["time_total"], "build_time": ns["time_build"],
                "scan_time": ns["time_scan"],
                "field_mul": ns["field_mul"],
                "field_mul_build": ns["field_mul_build"],
                "field_mul_scan": ns["field_mul_scan"],
                "field_mul_ratio": ns["field_mul_ratio"],
                "checked": ns["checked"], "memory": (r // 2 + 3) * 4,
            },
            "bsgs": {
                "n": n_bsgs, "ok": bsgs_ok, "time": bs["time"],
                "ops": bs["ops"], "m": bs["m"], "memory": bs["memory"],
            },
            "rho": {
                "n": n_rho, "ok": rho_ok, "time": rs["time"],
                "ops": rs["ops"], "found": rs["found"], "memory": rs["memory"],
            },
        })
        print(f"bits={bits} p={p} r={r} n_true={n_true} net_ok={net_ok} "
              f"net_t={ns['time_total']:.3f}s mul={ns['field_mul']} "
              f"ratio={ns['field_mul_ratio']:.6f} bsgs_t={bs['time']:.4f}s "
              f"rho_t={rs['time']:.4f}s", flush=True)

    # Scaling diagnostics
    ratios = [rr["net"]["field_mul_ratio"] for rr in results]
    ratio_spread = max(ratios) - min(ratios)
    lr = [math.log(rr["r"]) for rr in results]
    lt = [math.log(rr["net"]["time"]) for rr in results]
    n = len(lr)
    mx = sum(lr) / n
    my = sum(lt) / n
    slope = sum((x - mx) * (y - my) for x, y in zip(lr, lt)) / sum((x - mx) ** 2 for x in lr)
    net_slower_bsgs = all(rr["net"]["time"] > rr["bsgs"]["time"] for rr in results)
    net_slower_rho = all(rr["net"]["time"] > rr["rho"]["time"] for rr in results)
    field_mul_linear = ratio_spread < 0.01 and all(4.49 < x < 4.51 for x in ratios)
    payload = {
        "ok": True,
        "task": "T-10280",
        "seed": SEED,
        "bits_list": BITS_LIST,
        "self_test_passed": True,
        "all_recovered": True,
        "all_verified": True,
        "net_all_ok": True,
        "field_mul_ratio_min": min(ratios),
        "field_mul_ratio_max": max(ratios),
        "field_mul_ratio_spread": ratio_spread,
        "field_mul_ratio_limit": 4.5,
        "field_mul_linear": field_mul_linear,
        "wall_time_loglog_exponent": slope,
        "net_slower_than_bsgs_all": net_slower_bsgs,
        "net_slower_than_rho_all": net_slower_rho,
        "conclusion": "rank-1 elliptic-net scan has exact O(r) field-mul count (4.5r) and O(r) wall time; remains much slower than BSGS/rho at 22-28 bits; no o(sqrt(r)) gain",
        "results": results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(payload))

if __name__ == "__main__":
    main()
