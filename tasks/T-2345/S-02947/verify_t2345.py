#!/usr/bin/env python3
"""Fresh stdlib-only producer/verifier for T-2345: p=61, k=4 cell A=14880, d=8, phi=3840.
No peer code executed. Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import base64, gzip, json, math, os, sys
from collections import Counter

P = 61
A = 14880
D = 8
PHI = 3840
K = 4
C_VAL = 83664983757595749037941403948169896920343840462495712041
SQRT_BASE_R = 16039189228129839297449178760717079528751018741439315327184329991960521
BASE_R = SQRT_BASE_R ** 2
assert BASE_R == (P ** 16) * (C_VAL ** 2)
EXP_R = BASE_R ** K
assert EXP_R == (P ** 64) * (C_VAL ** 8)

def pad(v, d):
    v = list(v)
    return v + [0] * (d - len(v)) if len(v) < d else v[:d]
def poly_trim(a):
    while a and a[-1] == 0: a.pop()
    return a
def poly_mod(a, f, mod):
    a = list(a); df = len(f) - 1
    while len(a) - 1 >= df:
        top = a.pop()
        if top:
            c = top % mod
            sh = len(a) - df
            for i in range(df):
                a[sh + i] = (a[sh + i] - c * f[i]) % mod
    return poly_trim([x % mod for x in a])
def poly_mul_mod(a, b, f, mod):
    if not a or not b: return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return poly_mod([x % mod for x in res], f, mod)
def poly_pow_mod(a, e, f, mod):
    res = [1]; b = poly_mod(a, f, mod)
    while e:
        if e & 1: res = poly_mul_mod(res, b, f, mod)
        e >>= 1
        if e: b = poly_mul_mod(b, b, f, mod)
    return res
def poly_gcd_fp(a, b, p):
    a = poly_trim([x % p for x in a]); b = poly_trim([x % p for x in b])
    while b:
        # a mod b
        r = list(a); db = len(b) - 1; inv = pow(b[-1], -1, p)
        while len(r) - 1 >= db:
            top = r.pop()
            if top:
                c = top * inv % p; sh = len(r) - db
                for i in range(db): r[sh + i] = (r[sh + i] - c * b[i]) % p
        a, b = b, poly_trim([x % p for x in r])
    return a
def is_irred_rabin(f, p):
    d = len(f) - 1
    if d < 1 or f[-1] != 1: return False
    x = [0, 1]
    cur = x; pows = [cur]
    for _ in range(d):
        cur = poly_pow_mod(cur, p, f, p); pows.append(cur)
    if pows[d] != x: return False
    for q in prime_factors(d):
        diff = [(pows[d // q][i] if i < len(pows[d // q]) else 0) - (x[i] if i < len(x) else 0)
                for i in range(max(len(pows[d // q]), len(x)))]
        if len(poly_gcd_fp([c % p for c in diff], f, p)) > 1: return False
    return True
def prime_factors(n):
    out = set(); d = 2
    while d * d <= n:
        while n % d == 0: out.add(d); n //= d
        d += 1
    if n > 1: out.add(n)
    return out
def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == p: return True
        if n % p == 0: return False
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def _lcg(seed):
    state = seed & ((1 << 64) - 1)
    while True:
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        yield state >> 33

def find_irred(p, d):
    gen = _lcg(2338)
    while True:
        f = [next(gen) % p for _ in range(d)] + [1]
        if f[0] == 0: continue
        if is_irred_rabin(f, p): return f

def find_prim_root(A, p, d, f):
    e = (p ** d - 1) // A
    pf = prime_factors(A)
    one = [1] + [0] * (d - 1)
    gen = _lcg(2339)
    while True:
        x = [next(gen) % p for _ in range(d)]
        if all(v == 0 for v in x): continue
        g = poly_pow_mod(x, e, f, p); g = g + [0] * (d - len(g)); g = g[:d]
        if g == one: continue
        if pad(poly_pow_mod(g, A, f, p), d) != one: continue
        if all(pad(poly_pow_mod(g, A // q, f, p), d) != one for q in pf): return g

def hensel_lift_root(g, A, f, p, k):
    cur = list(g); prec = 1
    while prec < k:
        nxt = min(2 * prec, k); mod = p ** nxt
        invA = pow(A, -1, mod)
        xa = poly_pow_mod(cur, A, f, mod)
        xa = xa + [0] * (len(g) - len(xa))
        e = [(xa[0] - 1) % mod] + [xa[i] % mod for i in range(1, len(g))]
        xe = pad(poly_mul_mod(cur, e, f, mod), len(g))
        cur = [(cur[i] - invA * xe[i]) % mod for i in range(len(g))]
        prec = nxt
    mod = p ** k
    assert pad(poly_pow_mod(cur, A, f, mod), len(g)) == [1] + [0] * (len(g) - 1)
    assert [c % p for c in cur] == list(g)
    return cur
def find_split_primes(A, bound):
    primes = []; M = 1; k = (1 << 60) // A
    if k % 2: k += 1
    while M <= bound:
        q = k * A + 1
        if q.bit_length() == 61 and is_prime(q):
            primes.append(q); M *= q
        k += 2
    return primes, M
def prim_A_root_mod_q(A, q, pf_A):
    for h in range(2, 1000):
        w = pow(h, (q - 1) // A, q)
        if w != 1 and all(pow(w, A // r, q) != 1 for r in pf_A):
            return w
    raise RuntimeError("no root mod q")
def crt_reconstruct(residues, moduli):
    R = 0; M = 1
    for r, q in zip(residues, moduli):
        t = ((r - R) % q) * pow(M, -1, q) % q
        R += M * t; M *= q
    if R > M // 2: R -= M
    return R, M
def p_adic_val(n, p):
    v = 0
    while n % p == 0: n //= p; v += 1
    return v, n

def compute():
    # 1. order d
    d_chk = 1
    while pow(P, d_chk, A) != 1: d_chk += 1
    assert d_chk == D
    f = find_irred(P, D)
    g = find_prim_root(A, P, D, f)
    assert is_irred_rabin(f, P)
    one = [1] + [0] * (D - 1)
    assert pad(poly_pow_mod(g, A, f, P), D) == one
    pf_A = prime_factors(A)
    assert all(pad(poly_pow_mod(g, A // r, f, P), D) != one for r in pf_A)
    # 2. mu_A and close3
    dlog = {}; pows = [None] * A
    cur = one[:]
    for i in range(A):
        t = tuple(cur); dlog[t] = i; pows[i] = t
        cur = pad(poly_mul_mod(cur, g, f, P), D)
    assert len(dlog) == A
    neg1 = tuple([(-1) % P] + [0] * (D - 1))
    c2 = 1 if neg1 in dlog else 0
    assert c2 == 1 and dlog[neg1] == A // 2
    close3 = set()
    for a in range(A):
        ga = pows[a]
        tgt = tuple(((-1 - ga[0]) % P,) + tuple((-ga[j]) % P for j in range(1, D)))
        if tgt in dlog: close3.add((a, dlog[tgt]))
    assert len(close3) == 3719, len(close3)
    univ = {(A // 3, 2 * A // 3), (2 * A // 3, A // 3)}
    assert univ.issubset(close3)
    U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
    assert len(U_A) == PHI
    univ_orb = set(((u * (A // 3)) % A, (u * (2 * A // 3)) % A) for u in U_A)
    assert univ_orb == univ
    extra = sorted(close3 - univ); extra_set = set(extra)
    assert len(extra) == 3717
    # 3. Frobenius closure
    frob_extra = all(((P * a) % A, (P * b) % A) in extra_set for a, b in extra)
    assert frob_extra
    # 4. Hensel lifts
    G2 = hensel_lift_root(g, A, f, P, 2)
    G3 = hensel_lift_root(g, A, f, P, 3)
    p2, p3 = P * P, P ** 3
    pows2 = [one[:]]; pows3 = [one[:]]
    for _ in range(A - 1):
        pows2.append(pad(poly_mul_mod(pows2[-1], G2, f, p2), D))
        pows3.append(pad(poly_mul_mod(pows3[-1], G3, f, p3), D))
    local_flag = {}
    flagged2 = 0; flagged3 = 0
    for a, b in extra:
        s2 = [(pows2[a][j] + pows2[b][j] + (1 if j == 0 else 0)) % p2 for j in range(D)]
        if all(x == 0 for x in s2):
            flagged2 += 1
            s3 = [(pows3[a][j] + pows3[b][j] + (1 if j == 0 else 0)) % p3 for j in range(D)]
            if all(x == 0 for x in s3):
                flagged3 += 1; local_flag[(a, b)] = 2
            else:
                local_flag[(a, b)] = 1
        else:
            local_flag[(a, b)] = 0
    assert flagged2 == 6 and flagged3 == 0, (flagged2, flagged3)
    # 5. U_A orbits
    seen = set(); orb_size_hist = Counter(); inter_hist = Counter(); dg_hist = Counter()
    union_sz = 0; over_orbits = []; ord_reps = []; rows = {}; orbit_catalog = []
    for pair in extra:
        if pair in seen: continue
        a, b = pair
        orb = set(((u * a) % A, (u * b) % A) for u in U_A)
        inter = sorted(orb & extra_set)
        osz, isz = len(orb), len(inter)
        assert orb.isdisjoint(univ_orb)
        dg = isz * (PHI // osz)
        orb_size_hist[osz] += 1; inter_hist[isz] += 1; union_sz += osz
        fl = [x for x in inter if local_flag[x] > 0]
        orbit_catalog.append([inter[0][0], inter[0][1], osz, isz, 1 if fl else 0])
        if fl:
            assert osz == 960 and isz == 14 and dg == 14 * K and len(fl) == 2
            over_orbits.append((orb, inter))
            for xa, xb in inter:
                loc_v = Counter()
                for u in U_A:
                    ua, ub = (u * xa) % A, (u * xb) % A
                    if (ua, ub) in extra_set:
                        loc_v[1 + local_flag[(ua, ub)]] += 1
                assert loc_v == Counter({1: 12 * K, 2: 2 * K}), loc_v
                v61 = 16 * K
                rows[(xa, xb)] = [xa, xb, dg, local_flag[(xa, xb)], 1, v61, osz, isz]
                dg_hist[dg] += 1
        else:
            if len(ord_reps) < 3: ord_reps.append((inter[0], dg))
            for xa, xb in inter:
                rows[(xa, xb)] = [xa, xb, dg, 0, 0, dg, osz, isz]
                dg_hist[dg] += 1
        for x in inter: seen.add(x)
    assert len(over_orbits) == 3
    over_pairs = sorted(x for _, inter in over_orbits for x in inter)
    over_set = set(over_pairs)
    assert len(over_pairs) == 42
    over_pos = sum(len(orb) for orb, _ in over_orbits)
    assert over_pos == 2880
    frob_over = all(((P * a) % A, (P * b) % A) in over_set for a, b in over_pairs)
    assert frob_over
    assert dict(sorted(orb_size_hist.items())) == {8:18,16:36,60:3,120:21,240:168,480:420,960:1095}
    assert dict(sorted(inter_hist.items())) == {1:51,2:1617,4:81,6:6,10:3,14:3}
    assert sum(orb_size_hist.values()) == 1761 and union_sz == 1296540
    # 6. CRT exact resultants for 3 over reps + 3 ordinary reps
    crt_bound = 2 * (3 ** PHI)
    primes, M = find_split_primes(A, crt_bound)
    assert M > crt_bound
    targets = [inter[0] for _, inter in over_orbits] + [pair for pair, _ in ord_reps]
    res_lists = [[] for _ in targets]
    for q in primes:
        w = prim_A_root_mod_q(A, q, pf_A)
        qpows = [1] * A
        for i in range(1, A): qpows[i] = (qpows[i - 1] * w) % q
        for ti, (ta, tb) in enumerate(targets):
            prod = 1
            for u in U_A:
                val = qpows[(u * ta) % A] + qpows[(u * tb) % A] + 1
                if val >= q: val -= q
                if val >= q: val -= q
                prod = (prod * val) % q
            res_lists[ti].append(prod)
    over_R = []
    for i in range(3):
        R, _ = crt_reconstruct(res_lists[i], primes)
        assert R == EXP_R, (i, R == EXP_R)
        v61, cof = p_adic_val(R, P)
        assert v61 == 16 * K and cof == C_VAL ** (2 * K)
        over_R.append(R)
    ord_v = []
    for j in range(3):
        R, _ = crt_reconstruct(res_lists[3 + j], primes)
        v61, _ = p_adic_val(R, P)
        assert v61 == ord_reps[j][1]
        ord_v.append(v61)
    # 7. U_A scaling invariance across all 42 over pairs for one prime
    q0 = primes[0]; w0 = prim_A_root_mod_q(A, q0, pf_A)
    qp = [1] * A
    for i in range(1, A): qp[i] = (qp[i - 1] * w0) % q0
    def res_mod(ta, tb):
        prod = 1
        for u in U_A:
            val = qp[(u * ta) % A] + qp[(u * tb) % A] + 1
            if val >= q0: val -= q0
            if val >= q0: val -= q0
            prod = (prod * val) % q0
        return prod
    rep_res = [res_mod(*t) for t in targets[:3]]
    inv_ok = True
    for orb, inter in over_orbits:
        base = res_mod(*inter[0])
        for xa, xb in inter:
            if res_mod(xa, xb) != base: inv_ok = False
    assert inv_ok
    return {
        "p": P, "A": A, "d": D, "phi": PHI, "K": K, "c2": c2,
        "c3": len(close3), "univ": len(univ), "extra": len(extra),
        "orbits": sum(orb_size_hist.values()), "union": union_sz,
        "orbit_size_hist": {str(k): v for k, v in sorted(orb_size_hist.items())},
        "inter_hist": {str(k): v for k, v in sorted(inter_hist.items())},
        "over_orbits": len(over_orbits), "over_actual": len(over_pairs),
        "over_pos": over_pos, "flagged2": flagged2, "flagged3": flagged3,
        "dg_over": 14 * K, "v61_over": 16 * K, "e_over": 2 * K, "ratio": "8/7",
        "frobenius_extra": 1, "frobenius_over": 1,
        "crt_primes": len(primes), "crt_M_bits": M.bit_length(),
        "crt_bound_bits": crt_bound.bit_length(),
        "over_crt_ok": 3, "ordinary_crt_v": ord_v,
        "scaling_invariance_ok": inv_ok,
        "f": f, "g": g, "G2": G2, "G3": G3,
        "rows": [[*rows[k]] for k in sorted(rows)],
        "over_pairs": [list(x) for x in over_pairs],
        "over_R": [str(x) for x in over_R],
        "over_rows": [[a, b, str(EXP_R), 16 * K] for a, b in over_pairs],
        "orbit_catalog": orbit_catalog,
        "dg_hist": {str(k): v for k, v in sorted(dg_hist.items())},
    }

def main():
    res = compute()
    rows_path = "rows_t2345.json.gz.b64"
    if "--write-rows" in sys.argv:
        rows = {"p": P, "A": A, "d": D, "phi": PHI, "K": K,
                "extra_rows": res["rows"], "over_pairs": res["over_pairs"],
                "over_R": res["over_R"], "over_rows": res["over_rows"],
                "orbit_catalog": res["orbit_catalog"], "f": res["f"], "g": res["g"]}
        raw = json.dumps(rows, separators=(",", ":")).encode("ascii")
        b64 = base64.b64encode(gzip.compress(raw, 9)).decode("ascii")
        open(rows_path, "w").write(b64)
        print("wrote", rows_path, len(b64), file=sys.stderr)
    shipped_ok = None
    if os.path.exists(rows_path):
        shipped = json.loads(gzip.decompress(base64.b64decode(open(rows_path).read())).decode("ascii"))
        assert shipped["p"] == P and shipped["A"] == A and shipped["d"] == D and shipped["phi"] == PHI and shipped["K"] == K
        assert shipped["f"] == res["f"] and shipped["g"] == res["g"]
        assert shipped["extra_rows"] == res["rows"], "extra rows mismatch"
        assert shipped["over_pairs"] == res["over_pairs"], "over pairs mismatch"
        assert shipped["over_R"] == res["over_R"], "over R mismatch"
        assert shipped["over_rows"] == res["over_rows"], "over rows mismatch"
        assert shipped["orbit_catalog"] == res["orbit_catalog"], "orbit catalog mismatch"
        shipped_ok = True
    out = {k: res[k] for k in ("p","A","d","phi","K","c2","c3","univ","extra","orbits","union",
        "orbit_size_hist","inter_hist","over_orbits","over_actual","over_pos","flagged2","flagged3",
        "dg_over","v61_over","e_over","ratio","frobenius_extra","frobenius_over","crt_primes",
        "crt_M_bits","crt_bound_bits","over_crt_ok","ordinary_crt_v","scaling_invariance_ok","dg_hist")}
    out["ok"] = True
    out["shipped_rows_verified"] = bool(shipped_ok)
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))

if __name__ == "__main__":
    main()
