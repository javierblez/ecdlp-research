#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-8554:
order-3 endomorphism (phi) accelerated scalar multiplication on j=0 curves
E_b: y^2 = x^3 + 1 over pseudo-Mersenne primes p = 2^k - c for k=24 and k=32,
comparing generic binary scalar multiplication vs GLV/phi joint multiplication,
with standard `% p` field arithmetic vs Crandall/Solinas sparse-modulus
reduction.

Use b=1, find a small-height base point P of prime order q (q | (p+1-trace)),
use deterministic 128-bit input scalars (reduced mod q in both generic and
phi methods for a fair comparison), verify all computed points against an
independent affine reference, and measure average wall-clock time per scalar
multiplication with deterministic seeds.

Timing values are platform-dependent and are printed to stdout/report only;
ECDLP_RESULT_JSON contains deterministic correctness/configuration/count fields
so sandbox reproduction is exact.  Experimental only; no security claim.
"""
import json
import math
import random
import time


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_prep(p):
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    return q, s, z


def sqrt_mod(n, p, prep):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s, z = prep
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def affine_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return x3, y3


def affine_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = affine_add(R, Q, p)
        Q = affine_add(Q, Q, p)
        k >>= 1
    return R


def jac_to_aff(P, p):
    X, Y, Z = P
    if Z == 0:
        return None
    iz = pow(Z, -1, p)
    iz2 = iz * iz % p
    iz3 = iz2 * iz % p
    return X * iz2 % p, Y * iz3 % p


class Field:
    __slots__ = ("p", "k", "c", "base", "mask", "use_crandall")

    def __init__(self, p, k, c, use_crandall):
        self.p = p
        self.k = k
        self.c = c
        self.base = 1 << k
        self.mask = self.base - 1
        self.use_crandall = use_crandall

    def reduce_product(self, t):
        if not self.use_crandall:
            return t % self.p
        base = self.base
        mask = self.mask
        c = self.c
        while t >= base:
            t = (t & mask) + c * (t >> self.k)
        if t >= self.p:
            t -= self.p
        return t

    def mul(self, a, b):
        return self.reduce_product(a * b)

    def sqr(self, a):
        return self.reduce_product(a * a)

    def add(self, a, b):
        s = a + b
        if s >= self.p:
            s -= self.p
        return s

    def sub(self, a, b):
        s = a - b
        if s < 0:
            s += self.p
        return s


INF = (0, 1, 0)


def jac_dbl(P, f):
    X, Y, Z = P
    if Z == 0 or Y == 0:
        return INF
    Y2 = f.sqr(Y)
    S = f.mul(f.mul(X, 4), Y2)
    M = f.mul(f.sqr(X), 3)
    X3 = f.sub(f.sqr(M), f.add(S, S))
    Y3 = f.sub(f.mul(M, f.sub(S, X3)), f.mul(f.sqr(Y2), 8))
    Z3 = f.mul(f.mul(Y, Z), 2)
    return X3, Y3, Z3


def jac_add_mixed(P, Q, f, p):
    if Q is None:
        return P
    if P[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = P
    x2, y2 = Q
    Z1sq = f.sqr(Z1)
    U2 = f.mul(x2, Z1sq)
    S2 = f.mul(y2, f.mul(Z1sq, Z1))
    H = f.sub(U2, X1)
    R = f.sub(S2, Y1)
    if H == 0:
        if R == 0:
            return jac_dbl(P, f)
        return INF
    H2 = f.sqr(H)
    H3 = f.mul(H2, H)
    V = f.mul(X1, H2)
    X3 = f.sub(f.sub(f.sqr(R), H3), f.add(V, V))
    Y3 = f.sub(f.mul(R, f.sub(V, X3)), f.mul(Y1, H3))
    Z3 = f.mul(Z1, H)
    return X3, Y3, Z3


def scalar_mul_generic(k, G, f):
    if k == 0:
        return INF
    R = INF
    for i in range(k.bit_length() - 1, -1, -1):
        R = jac_dbl(R, f)
        if (k >> i) & 1:
            R = jac_add_mixed(R, G, f, f.p)
    return R


def build_phi_table(G, phiG, p):
    Gneg = (G[0], (-G[1]) % p)
    phiGneg = (phiG[0], (-phiG[1]) % p)
    table = {}
    for d1 in (-1, 0, 1):
        P1 = G if d1 == 1 else (Gneg if d1 == -1 else None)
        for d2 in (-1, 0, 1):
            P2 = phiG if d2 == 1 else (phiGneg if d2 == -1 else None)
            table[(d1, d2)] = affine_add(P1, P2, p)
    return table


def scalar_mul_phi(k1, k2, table, f):
    a1 = abs(k1)
    a2 = abs(k2)
    s1 = 1 if k1 >= 0 else -1
    s2 = 1 if k2 >= 0 else -1
    bits = max(a1.bit_length(), a2.bit_length())
    if bits == 0:
        return INF
    R = INF
    for i in range(bits - 1, -1, -1):
        R = jac_dbl(R, f)
        d1 = s1 if ((a1 >> i) & 1) else 0
        d2 = s2 if ((a2 >> i) & 1) else 0
        if d1 or d2:
            R = jac_add_mixed(R, table[(d1, d2)], f, f.p)
    return R


def factor_int(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def cornacchia_4p(p):
    limit = math.isqrt((4 * p) // 3) + 1
    for b in range(limit + 1):
        rem = 4 * p - 3 * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            return a, b
    raise RuntimeError("no Cornacchia solution")


def find_curve_order(p, prep):
    a, b = cornacchia_4p(p)
    traces = set()
    for t in (a, -a):
        traces.add(t)
    for num in (a + 3 * b, a - 3 * b):
        if num % 2 == 0:
            traces.add(num // 2)
            traces.add(-(num // 2))
    pts = []
    for x in range(1, 200):
        y = sqrt_mod((x * x * x + 1) % p, p, prep)
        if y is not None and y != 0:
            pts.append((x, y))
            if len(pts) >= 8:
                break
    candidates = []
    for t in traces:
        N = p + 1 - t
        if N > 0 and abs(t) <= 2 * math.isqrt(p):
            if all(affine_mul(N, P, p) is None for P in pts):
                candidates.append(N)
    if len(candidates) != 1:
        raise RuntimeError(f"trace selection failed: {candidates}")
    return candidates[0]


def find_cube_root_one(p, prep):
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError("no cube root of unity")


def round_div(num, den):
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def gauss_reduce(v1, v2):
    def norm(v):
        return v[0] * v[0] + v[1] * v[1]

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]

    while True:
        if norm(v2) < norm(v1):
            v1, v2 = v2, v1
        den = norm(v1)
        mu = round_div(dot(v1, v2), den)
        if mu == 0:
            return v1, v2
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])


def decompose_scalar(k, v1, v2, lam, q):
    def norm(v):
        return v[0] * v[0] + v[1] * v[1]

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]

    # Babai nearest-plane reduction of (k, 0) in the reduced basis v1, v2.
    c2 = round_div(dot((k, 0), v2), norm(v2))
    res = (k - c2 * v2[0], -c2 * v2[1])
    c1 = round_div(dot(res, v1), norm(v1))
    k1 = res[0] - c1 * v1[0]
    k2 = res[1] - c1 * v1[1]
    if (k1 + k2 * lam - k) % q != 0:
        raise RuntimeError("GLV decomposition failed")
    return k1, k2


def benchmark_curve(kbits, c):
    p = (1 << kbits) - c
    if not is_prime(p):
        raise RuntimeError("p not prime")
    prep = tonelli_prep(p)
    N = find_curve_order(p, prep)
    fac = factor_int(N)
    q_candidates = [q for q in fac if q > 100 and q % 3 == 1]
    if not q_candidates:
        raise RuntimeError("no prime subgroup q=1 mod 3")
    q = max(q_candidates)
    # Find a small-height generator P of exact prime order q.
    G = None
    for x in range(1, 1000000):
        y = sqrt_mod((x * x * x + 1) % p, p, prep)
        if y is None or y == 0:
            continue
        y = min(y, p - y)
        P = (x, y)
        if affine_mul(q, P, p) is None:
            G = P
            break
    if G is None:
        raise RuntimeError("generator search failed")
    beta = find_cube_root_one(p, prep)
    phiG = ((beta * G[0]) % p, G[1])
    if (phiG[1] * phiG[1] - (pow(phiG[0], 3, p) + 1)) % p != 0:
        raise RuntimeError("phi image not on curve")
    # Eigenvalue lambda of phi on <G> with lambda^2+lambda+1 = 0 mod q.
    s3 = sqrt_mod((-3) % q, q, tonelli_prep(q))
    inv2 = pow(2, -1, q)
    roots = [((-1 + s3) * inv2) % q, ((-1 - s3) * inv2) % q]
    lam = None
    for cand in roots:
        if (cand * cand + cand + 1) % q == 0 and affine_mul(cand, G, p) == phiG:
            lam = cand
            break
    if lam is None:
        raise RuntimeError("no GLV eigenvalue")
    v1 = (q, 0)
    v2 = ((-lam) % q, 1)
    v1, v2 = gauss_reduce(v1, v2)
    if abs(v1[0] * v2[1] - v2[0] * v1[1]) != q:
        raise RuntimeError("bad GLV basis determinant")

    # Deterministic 128-bit input scalars.
    rng = random.Random(0x8554 + kbits)
    n_trials = 64
    repeats = 80
    scalars = [rng.getrandbits(128) | (1 << 127) for _ in range(n_trials)]
    ks = [s % q for s in scalars]
    decomps = [decompose_scalar(kv, v1, v2, lam, q) for kv in ks]
    table = build_phi_table(G, phiG, p)

    fields = {
        "standard": Field(p, kbits, c, False),
        "crandall": Field(p, kbits, c, True),
    }
    # Verify Crandall reduction equality with `% p` on deterministic products.
    cr_checks = 0
    cr_ok = 0
    for i in range(1000):
        a = (pow(1234567 + i, 3, p) + 17 * i) % p
        b = (pow(7654321 + i, 3, p) + 29 * i) % p
        cr_checks += 1
        if fields["crandall"].reduce_product(a * b) == (a * b) % p:
            cr_ok += 1
    if cr_ok != cr_checks:
        raise RuntimeError("Crandall reduction mismatch")

    # Verify generic and phi methods against independent affine reference.
    correctness = {}
    for name, f in fields.items():
        gen_ok = 0
        phi_ok = 0
        for kv, (k1, k2) in zip(ks, decomps):
            ref = affine_mul(kv, G, p)
            Rg = scalar_mul_generic(kv, G, f)
            Rp = scalar_mul_phi(k1, k2, table, f)
            if jac_to_aff(Rg, p) == ref:
                gen_ok += 1
            if jac_to_aff(Rp, p) == ref:
                phi_ok += 1
        correctness[name] = (gen_ok, phi_ok)
        if gen_ok != n_trials or phi_ok != n_trials:
            raise RuntimeError(f"correctness failed for {name}")

    # Timing: average per scalar multiplication over deterministic trials.
    timings = {}
    for name, f in fields.items():
        t0 = time.perf_counter()
        for _ in range(repeats):
            for kv in ks:
                scalar_mul_generic(kv, G, f)
        t_gen = (time.perf_counter() - t0) / (n_trials * repeats) * 1e6
        t0 = time.perf_counter()
        for _ in range(repeats):
            for k1, k2 in decomps:
                scalar_mul_phi(k1, k2, table, f)
        t_phi = (time.perf_counter() - t0) / (n_trials * repeats) * 1e6
        timings[name] = (t_gen, t_phi)

    gen_std, phi_std = timings["standard"]
    gen_cr, phi_cr = timings["crandall"]
    timing_rows = {
        "generic_standard_us": round(gen_std, 3),
        "phi_standard_us": round(phi_std, 3),
        "generic_crandall_us": round(gen_cr, 3),
        "phi_crandall_us": round(phi_cr, 3),
        "phi_speedup_standard": round(gen_std / phi_std, 4),
        "phi_speedup_crandall": round(gen_cr / phi_cr, 4),
        "crandall_speedup_generic": round(gen_std / gen_cr, 4),
        "crandall_speedup_phi": round(phi_std / phi_cr, 4),
        "combined_over_generic_standard": round(gen_std / phi_cr, 4),
    }

    # Deterministic operation-count proxies (no wall-clock values in JSON).
    total_generic_dbl = sum(kv.bit_length() for kv in ks)
    total_generic_add = sum(kv.bit_count() for kv in ks)
    total_phi_dbl = sum(max(abs(k1).bit_length(), abs(k2).bit_length())
                        for k1, k2 in decomps)
    total_phi_add = 0
    for k1, k2 in decomps:
        a1, a2 = abs(k1), abs(k2)
        bits = max(a1.bit_length(), a2.bit_length())
        for i in range(bits):
            if ((a1 >> i) & 1) or ((a2 >> i) & 1):
                total_phi_add += 1
    prefix = f"k{kbits}"
    meta = {
        f"{prefix}_p": p,
        f"{prefix}_c": c,
        f"{prefix}_q": q,
        f"{prefix}_curve_order": N,
        f"{prefix}_generator_x": G[0],
        f"{prefix}_generator_y": G[1],
        f"{prefix}_lambda": lam,
        f"{prefix}_glv_v1_a": v1[0],
        f"{prefix}_glv_v1_b": v1[1],
        f"{prefix}_glv_v2_a": v2[0],
        f"{prefix}_glv_v2_b": v2[1],
        f"{prefix}_scalar_bits": 128,
        f"{prefix}_effective_scalar_bits": q.bit_length(),
        f"{prefix}_trials": n_trials,
        f"{prefix}_repeats": repeats,
        f"{prefix}_generic_std_correct": correctness["standard"][0],
        f"{prefix}_phi_std_correct": correctness["standard"][1],
        f"{prefix}_generic_crandall_correct": correctness["crandall"][0],
        f"{prefix}_phi_crandall_correct": correctness["crandall"][1],
        f"{prefix}_crandall_reduce_checked": cr_checks,
        f"{prefix}_crandall_reduce_ok": cr_ok,
        f"{prefix}_generic_total_doublings": total_generic_dbl,
        f"{prefix}_generic_total_additions": total_generic_add,
        f"{prefix}_phi_total_doublings": total_phi_dbl,
        f"{prefix}_phi_total_additions": total_phi_add,
    }
    return meta, timing_rows


def main():
    meta24, timing24 = benchmark_curve(24, 3)
    meta32, timing32 = benchmark_curve(32, 99)
    out = {"task": "T-8554", "timing_in_json": False, "no_security_claim": True}
    out.update(meta24)
    out.update(meta32)
    out["violations"] = 0
    out["ok"] = True
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8554 phi + Crandall benchmark (deterministic seeds; 128-bit input scalars).")
    print("Timing values below are wall-clock measurements (excluded from ECDLP_RESULT_JSON):")
    for kbits, row in ((24, timing24), (32, timing32)):
        print(f"k={kbits}: " + ", ".join(f"{key}={val}" for key, val in sorted(row.items())))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
