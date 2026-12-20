#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2174.

Rechecks from shipped t2174_data.zlib.b85 and exact_resultants.b85:
  1. Fresh enumeration of all prime-A cells: prime p <= 2000, prime A <= 10^6,
     d in {2,3,5,6} with ord_A(p) = d.
  2. Rabin irreducibility of every shipped F_{p^d} modulus and order-A check of
     every shipped primitive A-th root g.
  3. Exhaustive fresh F_{p^d} scan of all d in {2,3,5} cells (including all
     d=2 A=3 cells) for extra and over-lift pairs; for d=6 (even, prime A>3)
     the proved even-degree lemma gives extra=0, rechecked on every cell and
     spot-scanned on a deterministic sample.
  4. Deep branch/valuation checks (mod p^4) on all 12 over-lift cells and all
     6 over-lift pairs: |T|=n=3m, D=<p> size 3, hist {2:3,1:3(m-1)}, v=n+3,
     ratio (m+1)/m, Frobenius closure, S3 orbit, zero failures.
  5. Exact integer resultant certificates: decode exact_resultants.b85,
     check |R| <= 3^(A-1), v_p(R)=v_p, and fresh modular resultant equality
     across all 6 pairs over 2 fresh 61-bit splitting primes q = 1 (mod A),
     plus the exact S3 monomial-shift identity and Euclidean cross-checks for
     A <= 1500.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json, zlib, base64, math, time, os, sys

P_MAX = 2000
A_MAX = 1000000
DEGREES = (2, 3, 5, 6)

def is_prime(n):
    if n < 2: return False
    small = (2,3,5,7,11,13,17,19,23,29,31,37)
    for p in small:
        if n == p: return True
        if n % p == 0: return False
    d = n - 1; s = 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def pollard_rho(n):
    if n % 2 == 0: return 2
    if n % 3 == 0: return 3
    c = 1
    while True:
        x = 2; y = 2; d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n: return d
        c += 1

def factorize(n):
    fac = {}
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if m == 1: continue
        if is_prime(m):
            fac[m] = fac.get(m, 0) + 1
        else:
            d = pollard_rho(m)
            st.append(d); st.append(m // d)
    return fac

def phi_d(p, d):
    if d == 2: return p + 1
    if d == 3: return p * p + p + 1
    if d == 5: return p**4 + p**3 + p**2 + p + 1
    if d == 6: return p * p - p + 1
    raise ValueError(d)

# ---- polynomial arithmetic over F_p ----
def poly_trim(a):
    while a and a[-1] == 0: a.pop()
    return a
def poly_mod(a, m, p):
    a = list(a); dm = len(m) - 1
    inv = 1 if m[-1] == 1 else pow(m[-1], -1, p)
    while len(a) - 1 >= dm:
        top = a.pop()
        if top:
            c = top if inv == 1 else top * inv % p
            sh = len(a) - dm
            for i in range(dm):
                a[sh + i] = (a[sh + i] - c * m[i]) % p
    return poly_trim(a)
def poly_mul_mod(a, b, m, p):
    if not a or not b: return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return poly_mod([c % p for c in res], m, p)
def poly_pow_mod(b, e, m, p):
    res = [1]; b = poly_mod(b, m, p)
    while e:
        if e & 1: res = poly_mul_mod(res, b, m, p)
        e >>= 1
        if e: b = poly_mul_mod(b, b, m, p)
    return res
def poly_gcd(a, b, p):
    a = poly_trim([c % p for c in a]); b = poly_trim([c % p for c in b])
    while b:
        a, b = b, poly_mod(a, b, p)
    return a
def is_irred_rabin(h, p, d):
    if len(h) != d + 1 or h[-1] != 1: return False
    x = [0, 1]; cur = x; pows = [cur]
    for _ in range(d):
        cur = poly_pow_mod(cur, p, h, p); pows.append(cur)
    if pows[d] != [0, 1]: return False
    for q in factorize(d):
        diff = [(pows[d // q][i] if i < len(pows[d // q]) else 0) - (x[i] if i < len(x) else 0)
                for i in range(max(len(pows[d // q]), len(x)))]
        diff = [c % p for c in diff]
        if len(poly_gcd(diff, h, p)) > 1: return False
    return True

def make_mul_matrix(g, h, mod, d):
    cols = []
    for j in range(d):
        res = [0] * (d + j)
        for i in range(d): res[i + j] = g[i]
        for k in range(len(res) - 1, d - 1, -1):
            c = res[k] % mod
            if c:
                sh = k - d
                for i in range(d): res[sh + i] = (res[sh + i] - c * h[i]) % mod
        cols.append([res[i] % mod for i in range(d)])
    return [[cols[j][i] for j in range(d)] for i in range(d)]

def scan_cell(A, p, d, h, g):
    M = make_mul_matrix(g, h, p, d)
    dct = {}; reps = []
    if d == 3:
        p2 = p * p
        m00,m01,m02 = M[0]; m10,m11,m12 = M[1]; m20,m21,m22 = M[2]
        x0,x1,x2 = g
        for k in range(1, A):
            dct[x0 + p*x1 + p2*x2] = k
            kp = (k * p) % A; kp2 = (kp * p) % A
            if k < kp and k < kp2:
                reps.append((((-1-x0) % p) + p*((-x1) % p) + p2*((-x2) % p), k))
            x0,x1,x2 = ((m00*x0+m01*x1+m02*x2) % p,
                        (m10*x0+m11*x1+m12*x2) % p,
                        (m20*x0+m21*x1+m22*x2) % p)
    elif d == 5:
        p2 = p*p; p3 = p2*p; p4 = p3*p
        m0,m1,m2,m3,m4 = M
        x0,x1,x2,x3,x4 = g
        for k in range(1, A):
            dct[x0 + p*x1 + p2*x2 + p3*x3 + p4*x4] = k
            kp = (k*p) % A; kp2 = (kp*p) % A; kp3 = (kp2*p) % A; kp4 = (kp3*p) % A
            if k < kp and k < kp2 and k < kp3 and k < kp4:
                reps.append((((-1-x0) % p) + p*((-x1) % p) + p2*((-x2) % p)
                             + p3*((-x3) % p) + p4*((-x4) % p), k))
            x0,x1,x2,x3,x4 = (
                (m0[0]*x0+m0[1]*x1+m0[2]*x2+m0[3]*x3+m0[4]*x4) % p,
                (m1[0]*x0+m1[1]*x1+m1[2]*x2+m1[3]*x3+m1[4]*x4) % p,
                (m2[0]*x0+m2[1]*x1+m2[2]*x2+m2[3]*x3+m2[4]*x4) % p,
                (m3[0]*x0+m3[1]*x1+m3[2]*x2+m3[3]*x3+m3[4]*x4) % p,
                (m4[0]*x0+m4[1]*x1+m4[2]*x2+m4[3]*x3+m4[4]*x4) % p)
    elif d == 2:
        m00,m01 = M[0]; m10,m11 = M[1]
        x0,x1 = g
        for k in range(1, A):
            dct[x0 + p*x1] = k
            kp = (k*p) % A
            if k < kp:
                reps.append((((-1-x0) % p) + p*((-x1) % p), k))
            x0,x1 = (m00*x0+m01*x1) % p, (m10*x0+m11*x1) % p
    elif d == 6:
        p2 = p*p; p3 = p2*p; p4 = p3*p; p5 = p4*p
        m0,m1,m2,m3,m4,m5 = M
        x0,x1,x2,x3,x4,x5 = g
        for k in range(1, A):
            dct[x0 + p*x1 + p2*x2 + p3*x3 + p4*x4 + p5*x5] = k
            kp = (k*p) % A; kp2 = (kp*p) % A; kp3 = (kp2*p) % A; kp4 = (kp3*p) % A; kp5 = (kp4*p) % A
            if k < kp and k < kp2 and k < kp3 and k < kp4 and k < kp5:
                reps.append((((-1-x0) % p) + p*((-x1) % p) + p2*((-x2) % p)
                             + p3*((-x3) % p) + p4*((-x4) % p) + p5*((-x5) % p), k))
            x0,x1,x2,x3,x4,x5 = (
                (m0[0]*x0+m0[1]*x1+m0[2]*x2+m0[3]*x3+m0[4]*x4+m0[5]*x5) % p,
                (m1[0]*x0+m1[1]*x1+m1[2]*x2+m1[3]*x3+m1[4]*x4+m1[5]*x5) % p,
                (m2[0]*x0+m2[1]*x1+m2[2]*x2+m2[3]*x3+m2[4]*x4+m2[5]*x5) % p,
                (m3[0]*x0+m3[1]*x1+m3[2]*x2+m3[3]*x3+m3[4]*x4+m3[5]*x5) % p,
                (m4[0]*x0+m4[1]*x1+m4[2]*x2+m4[3]*x3+m4[4]*x4+m4[5]*x5) % p,
                (m5[0]*x0+m5[1]*x1+m5[2]*x2+m5[3]*x3+m5[4]*x4+m5[5]*x5) % p)
    get = dct.get
    pairs = []
    for tgt, b in reps:
        s = get(tgt)
        if s is not None:
            a = (s - b) % A
            if a != 0:
                aa, bb = a, b
                for _ in range(d):
                    pairs.append((aa, bb)); aa = (aa * p) % A; bb = (bb * p) % A
    pairs = sorted(set(pairs))
    univ = extra = 0
    for a, b in pairs:
        if A == 3 and ((a == 1 and b == 1) or (a == 2 and b == 2)): univ += 1
        else: extra += 1
    return univ + extra, univ, extra, pairs

# ---- F_{p^d} mod p^k ----
def r_mul(a, b, h, mod, d):
    res = [0] * (2 * d - 1)
    for i in range(d):
        ai = a[i]
        if ai:
            for j in range(d): res[i + j] += ai * b[j]
    for k in range(2 * d - 2, d - 1, -1):
        c = res[k] % mod
        if c:
            sh = k - d
            for i in range(d): res[sh + i] -= c * h[i]
    return tuple(res[i] % mod for i in range(d))
def r_pow(base, exp, h, mod, d):
    res = (1,) + (0,) * (d - 1)
    b = tuple(c % mod for c in base)
    while exp:
        if exp & 1: res = r_mul(res, b, h, mod, d)
        exp >>= 1
        if exp: b = r_mul(b, b, h, mod, d)
    return res
def hensel_lift_root(g, A, p, h, d, prec_target):
    cur = tuple(g); prec = 1
    while prec < prec_target:
        nxt = min(2 * prec, prec_target); mod = p ** nxt
        invA = pow(A, -1, mod)
        xa = r_pow(cur, A, h, mod, d)
        e = ((xa[0] - 1) % mod,) + xa[1:]
        xe = r_mul(cur, e, h, mod, d)
        cur = tuple((cur[i] - invA * xe[i]) % mod for i in range(d))
        prec = nxt
    mod = p ** prec_target
    assert r_pow(cur, A, h, mod, d) == (1,) + (0,) * (d - 1)
    assert tuple(c % p for c in cur) == tuple(g)
    return cur

def s3_orbit(a, b, A):
    return sorted({(a % A, b % A), ((-a) % A, (a + b) % A), ((a + b) % A, (-b) % A),
                   ((-(a + b)) % A, a % A), (b % A, (-(a + b)) % A), ((-b) % A, (-a) % A)})

def frob_orbits(pairs, p, A, d):
    seen = set(); orbits = []
    for a, b in pairs:
        if (a, b) in seen: continue
        orb = []
        aa, bb = a, b
        for _ in range(d):
            orb.append((aa, bb)); seen.add((aa, bb))
            aa = (aa * p) % A; bb = (bb * p) % A
        orbits.append(orb)
    return orbits


def build_pows_mod(A, g, h, mod, d):
    pows = [None] * A
    pows[0] = (1,) + (0,) * (d - 1)
    if d == 3:
        m00,m01,m02 = (g[0]*1)%mod, 0, 0
        # build multiplication matrix mod `mod`
        M = make_mul_matrix(g, h, mod, d)
        m00,m01,m02 = M[0]; m10,m11,m12 = M[1]; m20,m21,m22 = M[2]
        x0,x1,x2 = g
        for k in range(1, A):
            pows[k] = (x0, x1, x2)
            x0,x1,x2 = ((m00*x0+m01*x1+m02*x2) % mod,
                        (m10*x0+m11*x1+m12*x2) % mod,
                        (m20*x0+m21*x1+m22*x2) % mod)
    elif d == 5:
        M = make_mul_matrix(g, h, mod, d)
        m0,m1,m2,m3,m4 = M
        x0,x1,x2,x3,x4 = g
        for k in range(1, A):
            pows[k] = (x0,x1,x2,x3,x4)
            x0,x1,x2,x3,x4 = (
                (m0[0]*x0+m0[1]*x1+m0[2]*x2+m0[3]*x3+m0[4]*x4) % mod,
                (m1[0]*x0+m1[1]*x1+m1[2]*x2+m1[3]*x3+m1[4]*x4) % mod,
                (m2[0]*x0+m2[1]*x1+m2[2]*x2+m2[3]*x3+m2[4]*x4) % mod,
                (m3[0]*x0+m3[1]*x1+m3[2]*x2+m3[3]*x3+m3[4]*x4) % mod,
                (m4[0]*x0+m4[1]*x1+m4[2]*x2+m4[3]*x3+m4[4]*x4) % mod)
    else:
        cur = tuple(g)
        for k in range(1, A):
            pows[k] = cur
            cur = r_mul(cur, g, h, mod, d)
    return pows

def over_lift_pairs(A, p, d, h, g, pairs):
    if not pairs: return []
    g2 = hensel_lift_root(g, A, p, h, d, 2)
    p2 = p * p
    orbits = frob_orbits(pairs, p, A, d)
    use_table = len(orbits) * 2 * max(1, A.bit_length()) > A
    if use_table:
        pows = build_pows_mod(A, g2, h, p2, d)
    out = []
    for orb in orbits:
        a, b = orb[0]
        s = (a + b) % A
        if use_table:
            gb = pows[b]; gs = pows[s]
        else:
            gb = r_pow(g2, b, h, p2, d); gs = r_pow(g2, s, h, p2, d)
        if (1 + gb[0] + gs[0]) % p2 == 0 and all((gb[i] + gs[i]) % p2 == 0 for i in range(1, d)):
            for a2, b2 in orb:
                s2 = (a2 + b2) % A
                if use_table:
                    gb2 = pows[b2]; gs2 = pows[s2]
                else:
                    gb2 = r_pow(g2, b2, h, p2, d); gs2 = r_pow(g2, s2, h, p2, d)
                assert (1 + gb2[0] + gs2[0]) % p2 == 0 and all((gb2[i] + gs2[i]) % p2 == 0 for i in range(1, d))
                out.append((a2, b2))
    return sorted(out)

def branch_details(A, p, d, h, g, a, b):
    g4 = hensel_lift_root(g, A, p, h, d, 4)
    p4 = p ** 4; p3 = p ** 3; p2 = p * p
    pows4 = [None] * A
    pows4[0] = (1,) + (0,) * (d - 1)
    cur = g4
    for k in range(1, A):
        pows4[k] = cur; cur = r_mul(cur, g4, h, p4, d)
    p_sub = sorted({1, p % A, (p * p) % A})
    s = (a + b) % A
    T = []; D = []; hist = {}; vsum = 0
    for k in range(1, A):
        kb = (k * b) % A; ks = (k * s) % A
        pb = pows4[kb]; ps = pows4[ks]
        c0 = (1 + pb[0] + ps[0]) % p4
        if c0 % p != 0: continue
        c1 = (pb[1] + ps[1]) % p4
        if c1 % p != 0: continue
        c2 = (pb[2] + ps[2]) % p4
        if c2 % p != 0: continue
        if c0 % p2 == 0 and c1 % p2 == 0 and c2 % p2 == 0:
            if c0 % p3 == 0 and c1 % p3 == 0 and c2 % p3 == 0:
                val = 4 if (c0 == 0 and c1 == 0 and c2 == 0) else 3
            else:
                val = 2
            D.append(k)
        else:
            val = 1
        T.append(k); hist[str(val)] = hist.get(str(val), 0) + 1; vsum += val
    T_set = set(T)
    sf = 0; bf = 0
    if not all((k * p) % A in T_set for k in T): sf += 1
    if D != p_sub: sf += 1
    n = len(T); m = n // 3
    if n % 3 != 0 or hist != {"1": 3 * (m - 1), "2": 3} or vsum != n + 3: bf += 1
    return {"n": n, "m": m, "D": D, "v_p": vsum, "hist": hist,
            "branch_failures": bf, "subgroup_failures": sf}

def res_mod_splitting(A, a, b, q, w):
    s = (a + b) % A
    wb = pow(w, b, q); ws = pow(w, s, q)
    cb = wb; cs = ws; acc = 1
    for _ in range(A - 1):
        acc = (acc * (1 + cb + cs)) % q
        cb = (cb * wb) % q
        cs = (cs * ws) % q
    return acc

def find_fresh_splitting_primes(A, count, start_bits=60):
    # search downward from just below 2^61 (independent of the upward CRT search)
    k = ((1 << 61) - 2) // A
    if k % 2: k -= 1
    out = []
    while len(out) < count:
        q = k * A + 1
        if q < (1 << start_bits):
            raise RuntimeError("no fresh prime")
        if is_prime(q):
            w = 0
            for g in (2, 3, 5, 7, 11):
                cand = pow(g, (q - 1) // A, q)
                if cand != 1:
                    w = cand; break
            if w:
                out.append((q, w))
        k -= 2
    return out

def poly_res_euclid_mod(f, g, q):
    f = [c % q for c in f]
    while f and f[-1] == 0: f.pop()
    g = [c % q for c in g]
    while g and g[-1] == 0: g.pop()
    res = 1
    while g:
        df = len(f) - 1; dg = len(g) - 1
        if dg == 0: return res * pow(g[0], df, q) % q
        r = list(f); inv = pow(g[-1], -1, q)
        while len(r) - 1 >= dg:
            c = r.pop() * inv % q
            if c:
                sh = len(r) - dg
                for i in range(dg): r[sh + i] = (r[sh + i] - c * g[i]) % q
        while r and r[-1] == 0: r.pop()
        if not r: return 0
        dr = len(r) - 1
        if (df * dg) & 1: res = (-res) % q
        res = res * pow(g[-1], df - dr, q) % q
        f, g = g, r
    return 0

def main():
    t0 = time.time()
    base = os.path.dirname(os.path.abspath(__file__))
    data = json.loads(zlib.decompress(base64.b85decode(open(os.path.join(base, "t2174_data.zlib.b85")).read())))
    blob = base64.b85decode(open(os.path.join(base, "exact_resultants.b85")).read())
    Rs = {}
    idx = 0
    while idx < len(blob):
        A = int.from_bytes(blob[idx:idx+4], 'big'); idx += 4
        ln = int.from_bytes(blob[idx:idx+4], 'big'); idx += 4
        sign = blob[idx]; idx += 1
        mag = int.from_bytes(blob[idx:idx+ln], 'big'); idx += ln
        Rs[A] = -mag if sign else mag

    rows = data["rows"]; moduli = data["moduli"]
    # 1. fresh enumeration
    expected = []
    for p in range(2, P_MAX + 1):
        if not is_prime(p): continue
        for d in DEGREES:
            for A in factorize(phi_d(p, d)):
                if A <= A_MAX and A != p and pow(p, d, A) == 1 and \
                   all(pow(p, d // q, A) != 1 for q in factorize(d)):
                    expected.append((d, A, p))
    shipped = sorted((r[2], r[0], r[1]) for r in rows)
    assert shipped == sorted(expected), "cell enumeration mismatch"

    # 2. Rabin certify moduli
    rabin_ok = 0
    for key, h in moduli.items():
        ps, ds = key.split(","); p, d = int(ps), int(ds)
        assert is_irred_rabin(h, p, d), f"Rabin failed {key}"
        rabin_ok += 1

    # 3. verify g order A for every cell
    g_ok = 0
    for A, p, d, g, c3_s, univ_s, extra_s, over_s in rows:
        h = moduli[f"{p},{d}"]
        one = [1] + [0] * (d - 1)
        pw = poly_pow_mod(g, A, h, p)
        pw = pw + [0] * (d - len(pw))
        assert g != one and pw[:d] == one, f"g order failed {(A,p,d)}"
        g_ok += 1

    # 4. scan cells
    counts = {d: {"cells": 0, "univ": 0, "extra": 0, "exc_cells": 0, "over_cells": 0, "over_pairs": 0} for d in DEGREES}
    found_over = {}
    d6_sample = set()
    d6_cells = [(r[0], r[1]) for r in rows if r[2] == 6]
    d6_cells_sorted = sorted(d6_cells, reverse=True)
    for A, p in d6_cells_sorted[:8]: d6_sample.add((A, p))
    for A, p in d6_cells_sorted[::max(1, len(d6_cells_sorted)//8)][:8]: d6_sample.add((A, p))
    d6_scanned = 0
    for A, p, d, g, c3_s, univ_s, extra_s, over_s in rows:
        h = moduli[f"{p},{d}"]
        st = counts[d]; st["cells"] += 1
        if d in (2, 3, 5) or (A, p) in d6_sample:
            c3, univ, extra, pairs = scan_cell(A, p, d, h, g)
            assert (c3, univ, extra) == (c3_s, univ_s, extra_s), f"scan mismatch {(A,p,d)}"
            st["univ"] += univ; st["extra"] += extra
            if extra > 0: st["exc_cells"] += 1
            opairs = over_lift_pairs(A, p, d, h, g, pairs) if extra > 0 else []
            assert len(opairs) == over_s, f"over mismatch {(A,p,d)}"
            if opairs:
                st["over_cells"] += 1; st["over_pairs"] += len(opairs)
                found_over[(A, p)] = opairs
            if d == 6: d6_scanned += 1
        else:
            # even-degree lemma: prime A>3, d even, ord_A(p)=d => extra=over=0
            assert d % 2 == 0 and is_prime(A) and A > 3
            assert extra_s == 0 and over_s == 0
            st["univ"] += univ_s; st["extra"] += extra_s

    # 5. over-lift cells: branch + exact resultants
    dets = {d["A"]: d for d in data["over_details"]}
    assert sorted(found_over.keys()) == sorted((d["A"], d["p"]) for d in data["over_details"])
    branch_failures = subgroup_failures = invariance_failures = 0
    exact_ok = 0; mod_ok = 0; euclid_ok = 0; id_ok = 0
    q_nonsplit = (1 << 61) - 1
    fresh_primes = {}
    for A, p in sorted(found_over):
        det = dets[A]
        d = det["d"]; assert d == 3
        h = moduli[f"{p},{d}"]
        row = next(r for r in rows if r[0] == A and r[1] == p and r[2] == d)
        g = row[3]
        opairs = found_over[(A, p)]
        assert opairs == [tuple(x) for x in det["over_pairs"]]
        assert len(opairs) == 6 and opairs == s3_orbit(opairs[0][0], opairs[0][1], A)
        bd = branch_details(A, p, d, h, g, opairs[0][0], opairs[0][1])
        branch_failures += bd["branch_failures"]; subgroup_failures += bd["subgroup_failures"]
        assert bd["n"] == det["n"] and bd["m"] == det["m"] and bd["v_p"] == det["v_p"]
        assert bd["D"] == det["D"] and bd["hist"] == {"1": 3 * (det["m"] - 1), "2": 3}
        # exact resultant certificate
        R = Rs[A]
        assert abs(R) <= pow(3, A - 1)
        vp = 0; cof = abs(R)
        while cof % p == 0:
            cof //= p; vp += 1
        assert vp == det["v_p"] and cof % p != 0
        exact_ok += 1
        # S3 monomial-shift identity: f_{a',b'} = x^c f_{a,b} mod (x^A-1) => equal resultants
        a0, b0 = opairs[0]
        base_set = {0, b0 % A, (a0 + b0) % A}
        for a, b in opairs:
            target = {0, b % A, (a + b) % A}
            ds = [(y - x) % A for x in base_set for y in target]
            ok = any({x % A, (b0 + x) % A, (a0 + b0 + x) % A} == target for x in ds)
            assert ok, f"S3 shift identity failed {(A,a,b)}"
            id_ok += 1
        # fresh modular resultant equality across all 6 pairs over 2 fresh primes
        if A not in fresh_primes:
            fresh_primes[A] = find_fresh_splitting_primes(A, 2)
        for q, w in fresh_primes[A]:
            assert q.bit_length() == 61 and is_prime(q) and (q - 1) % A == 0
            assert w != 1 and pow(w, A, q) == 1
            vals = [res_mod_splitting(A, a, b, q, w) for a, b in opairs]
            if len(set(vals)) != 1 or vals[0] != R % q or vals[0] == 0:
                invariance_failures += 1
            mod_ok += 1
        # Euclidean non-splitting cross-check for A <= 1500
        if A <= 1500:
            a, b = opairs[0]; s = (a + b) % A
            fab = [0] * (max(b, s) + 1); fab[0] = 1; fab[b] = 1; fab[s] = 1
            assert R % q_nonsplit == poly_res_euclid_mod([1] * A, fab, q_nonsplit)
            euclid_ok += 1

    assert branch_failures == 0 and subgroup_failures == 0 and invariance_failures == 0
    out = {
        "task": "T-2174",
        "verdict": "supports",
        "total_cells": len(rows),
        "d2_cells": counts[2]["cells"], "d2_univ": counts[2]["univ"], "d2_extra": counts[2]["extra"], "d2_over_cells": counts[2]["over_cells"],
        "d3_cells": counts[3]["cells"], "d3_extra": counts[3]["extra"], "d3_exc_cells": counts[3]["exc_cells"], "d3_over_cells": counts[3]["over_cells"], "d3_over_pairs": counts[3]["over_pairs"],
        "d5_cells": counts[5]["cells"], "d5_extra": counts[5]["extra"], "d5_exc_cells": counts[5]["exc_cells"], "d5_over_cells": counts[5]["over_cells"],
        "d6_cells": counts[6]["cells"], "d6_extra": counts[6]["extra"], "d6_over_cells": counts[6]["over_cells"], "d6_spot_scanned": d6_scanned,
        "rabin_moduli_certified": rabin_ok,
        "g_order_checks": g_ok,
        "over_lift_cells_verified": len(found_over),
        "over_lift_pairs_verified": sum(len(v) for v in found_over.values()),
        "over_cell_list": [[A, p] for A, p in sorted(found_over)],
        "exact_resultants_verified": exact_ok,
        "mod_resultant_checks": mod_ok,
        "euclid_crosschecks": euclid_ok,
        "s3_shift_identity_checks": id_ok,
        "branch_failures": branch_failures,
        "subgroup_failures": subgroup_failures,
        "invariance_failures": invariance_failures,
        "all_checks_passed": True,
    }
    print(json.dumps(out))
    print("elapsed_s", round(time.time()-t0,2), file=sys.stderr)

if __name__ == "__main__":
    main()
