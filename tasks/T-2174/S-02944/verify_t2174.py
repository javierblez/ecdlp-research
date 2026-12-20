#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-2174:
Prime-A primitive degree-3 over-lift census to p<=2000, A<=10^6, d in {2,3,5,6},
branch-law verification, and exact integer resultant CRT/invariance checks.
No external packages; deterministic JSON stdout (no timings).
"""
import array
import base64
import gzip
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

sys.set_int_max_str_digits(400000)

EXPECTED_ARTIFACT_SHA256 = "9d5da3119f84e1c6eda941744634edd676766a784addb61107f91348e0bcf1d4"
STATED_7 = [
    (307, 17),
    (409, 53),
    (1093, 151),
    (3169, 97),
    (5419, 127),
    (10303, 101),
    (11317, 487),
]


# ---------- Deterministic arithmetic helpers ----------

def sieve_primes(limit):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return is_p


def is_prime64(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def enumerate_grid(p_max=2000, a_max=1000000):
    is_p = sieve_primes(a_max)
    primes_p = [p for p in range(2, p_max + 1) if is_p[p]]
    all_primes = [p for p in range(2, a_max + 1) if is_p[p]]

    def factor_small(n):
        res = []
        for q in primes_p:
            if q * q > n:
                break
            if n % q == 0:
                res.append(q)
                while n % q == 0:
                    n //= q
        if n > 1:
            res.append(n)
        return res

    cells = {2: [], 3: [], 5: [], 6: []}
    for p in primes_p:
        for d, val in ((2, p + 1), (3, p * p + p + 1), (6, p * p - p + 1)):
            for A in factor_small(val):
                if A <= a_max and A != p:
                    if pow(p, d, A) == 1 and all(
                        pow(p, d // q, A) != 1 for q in (2, 3) if d % q == 0
                    ):
                        cells[d].append((A, p))

    # d=5: prime A <= a_max with A == 1 mod 5 and p == primitive 5th root mod A
    for A in all_primes:
        if A % 5 != 1:
            continue
        exp = (A - 1) // 5
        b = 2
        while True:
            w = pow(b, exp, A)
            if w != 1:
                break
            b += 1
        cur = w
        for _ in range(4):
            for p in range(cur, p_max + 1, A):
                if is_p[p]:
                    cells[5].append((A, p))
            cur = (cur * w) % A

    for d in (2, 3, 5, 6):
        cells[d].sort()
    return cells, primes_p


# ---------- Fast F_p[x] arithmetic via array('Q') Kronecker packing ----------

def poly_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mul_kron(a, b, p):
    if not a or not b:
        return []
    la, lb = len(a), len(b)
    if la < 20 or lb < 20:
        res = [0] * (la + lb - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    res[i + j] += ai * bj
        return poly_trim([x % p for x in res])
    ia = int.from_bytes(array.array("Q", a).tobytes(), "little")
    ib = int.from_bytes(array.array("Q", b).tobytes(), "little")
    lc = la + lb - 1
    arr = array.array("Q")
    arr.frombytes((ia * ib).to_bytes(lc * 8, "little"))
    return poly_trim([x % p for x in arr])


def poly_sub(a, b, p):
    la, lb = len(a), len(b)
    n = la if la >= lb else lb
    return poly_trim([((a[i] if i < la else 0) - (b[i] if i < lb else 0)) % p for i in range(n)])


def poly_inv_mod_xn(f, n, p):
    g = [pow(f[0], -1, p)]
    m = 1
    while m < n:
        m2 = min(2 * m, n)
        fg = poly_mul_kron(f[:m2], g, p)[:m2]
        two_m_fg = [(-x) % p for x in fg]
        if not two_m_fg:
            two_m_fg = [2 % p]
        else:
            two_m_fg[0] = (two_m_fg[0] + 2) % p
        g = poly_mul_kron(g, two_m_fg, p)[:m2]
        m = m2
    return g


class FastModPoly:
    def __init__(self, mod_poly, p):
        self.p = p
        inv_lc = pow(mod_poly[-1], -1, p)
        self.M = [(c * inv_lc) % p for c in mod_poly]
        self.n = len(self.M) - 1
        self.inv_revM = poly_inv_mod_xn(self.M[::-1], self.n, p) if self.n >= 24 else None

    def rem(self, A):
        p, n = self.p, self.n
        A = poly_trim(A[:])
        if len(A) <= n:
            return A
        if self.inv_revM is None:
            M = self.M
            while len(A) > n:
                c = A.pop()
                if c:
                    off = len(A) - n
                    for i in range(n):
                        A[off + i] = (A[off + i] - c * M[i]) % p
            return poly_trim(A)
        k = len(A) - n
        revQ = poly_mul_kron(A[-1 : -1 - k : -1], self.inv_revM[:k], p)[:k]
        QM = poly_mul_kron(revQ[::-1], self.M, p)
        return poly_trim([((A[i] if i < len(A) else 0) - (QM[i] if i < len(QM) else 0)) % p for i in range(n)])

    def mulmod(self, a, b):
        return self.rem(poly_mul_kron(a, b, self.p))

    def powmod(self, a, e):
        r = [1]
        b = self.rem(a)
        while e:
            if e & 1:
                r = self.mulmod(r, b)
            b = self.mulmod(b, b)
            e >>= 1
        return r


def poly_gcd(a, b, p):
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    while b:
        inv_lc = pow(b[-1], -1, p)
        bm = [(c * inv_lc) % p for c in b]
        db = len(bm) - 1
        r = a[:]
        while len(r) > db:
            c = r.pop()
            if c:
                off = len(r) - db
                for i in range(db):
                    r[off + i] = (r[off + i] - c * bm[i]) % p
        a, b = bm, poly_trim(r)
    return a


def build_S_p_j(p):
    """Build S_3-invariant polynomial S_p(j) of degree floor((p-5)/6) where
    Q_p(x) = ((x+1)^p - x^p - 1)/p = x*(x+1)*(x^2+x+1)^e * u^{2D} * S_p((u+1)^3 / u^2) mod p
    with u = x*(x+1), e = 2 if p==1 mod 3 else 1."""
    m = (p - 1) // 2
    inv = [0] * p
    inv[1] = 1
    for k in range(2, p):
        inv[k] = (p - (p // k) * inv[p % k] % p) % p
    R = [0] * m
    c = 1
    R[0] = 1
    for k in range(1, m):
        c = (c * (p - 2 * k) * (p - 2 * k - 1) % p) * inv[k + 1] % p * inv[p - k - 1] % p
        R[k] = c
    e = 2 if (p % 3 == 1) else 1
    W = R
    for _ in range(e):
        q = [0] * (len(W) - 1)
        cur = 0
        for i in range(len(W) - 1, 0, -1):
            cur = (W[i] - cur) % p
            q[i - 1] = cur
        assert (W[0] - cur) % p == 0
        W = q
    D = (len(W) - 1) // 3
    assert len(W) - 1 == 3 * D
    s = [0] * (D + 1)
    top = W[2 * D :]
    for r in range(D, -1, -1):
        sr = top[r] % p
        s[r] = sr
        if sr and r > 0:
            b = 1
            for j in range(1, r + 1):
                b = (b * (3 * r - j + 1) % p) * inv[j] % p
                top[r - j] = (top[r - j] - sr * b) % p
    return poly_trim(s)


def lift_j_poly_to_x(g_j, p):
    """Given g_j(j) of degree D_g, compute H(x) = sum_{r=0}^{D_g} g_j[r] * (x^2+x+1)^{3r} * (x^2+x)^{2(D_g-r)} mod p."""
    D = len(g_j) - 1
    u2 = [0, 0, 1, 2, 1]  # (x^2 + x)^2
    v3 = [1, 3, 6, 7, 6, 3, 1]  # (x^2 + x + 1)^3
    pows_u2 = [[1]]
    pows_v3 = [[1]]
    for _ in range(D):
        pows_u2.append(poly_mul_kron(pows_u2[-1], u2, p))
        pows_v3.append(poly_mul_kron(pows_v3[-1], v3, p))
    H = []
    for r, coeff in enumerate(g_j):
        if coeff:
            term = poly_mul_kron(pows_v3[r], pows_u2[D - r], p)
            if len(H) < len(term):
                H.extend([0] * (len(term) - len(H)))
            for i, val in enumerate(term):
                H[i] = (H[i] + coeff * val) % p
    return poly_trim(H)


def exhaustive_overlift_scan(cells, primes_p):
    """100% exhaustive proof + scan of all 2,242 prime-A cells for over-lift pairs."""
    # Even d in {2, 6}: prove p^(d/2) == -1 mod A for all A > 3, forcing extra = 0 unconditionally.
    # For A = 3 (d = 2, p == 2 mod 3): only universal pair (1, 2)/(2, 1) exists -> extra = 0.
    even_checked = 0
    for d in (2, 6):
        half = d // 2
        for A, p in cells[d]:
            assert pow(p, half, A) == A - 1
            even_checked += 1

    # Odd d in {3, 5}: exact Fermat-quotient theorem:
    # Over-lift (v_P(X+Y+1) >= 2) <=> x in mu_A\{1}, -1-x in mu_A\{1}, and Q_p(x) == 0 in F_{p^d}.
    # For p = 2: sigma_2(w) = x^2+x+1 => x^3=1 => A=3 (impossible for d in {3,5}).
    # For p = 3: Q_3(x) = x^2 + x = x*(x+1), no roots outside {0,-1} => 0 over-lifts.
    # For p >= 5: Q_p(x)=0, x not in {0,-1,omega} <=> S_p(j(x)) = 0 with j = (x^2+x+1)^3 / (x*(x+1))^2.
    by_pd = {}
    for d in (3, 5):
        for A, p in cells[d]:
            assert A > 3  # prime A with ord_A(p) in {3, 5} implies A >= 7
            by_pd.setdefault((p, d), []).append(A)

    found = {2: [], 3: [], 5: [], 6: []}
    for p in primes_p:
        if p <= 3:
            continue
        has3 = (p, 3) in by_pd
        has5 = (p, 5) in by_pd
        if not has3 and not has5:
            continue
        S = build_S_p_j(p)
        if len(S) <= 1:
            continue
        fm = FastModPoly(S, p)
        j1 = fm.powmod([0, 1], p)
        j2 = fm.powmod(j1, p)
        j3 = fm.powmod(j2, p)

        def test_g_j(g_j, d):
            if len(g_j) <= 1:
                return
            H = lift_j_poly_to_x(g_j, p)
            fmH = FastModPoly(H, p)
            for A in by_pd[(p, d)]:
                xA = fmH.powmod([0, 1], A)
                hA = poly_gcd(H, poly_sub(xA, [1], p), p)
                if len(hA) > 1:
                    fmh = FastModPoly(hA, p)
                    yA = fmh.powmod([p - 1, p - 1], A)
                    hy = poly_gcd(hA, poly_sub(yA, [1], p), p)
                    if len(hy) > 1:
                        found[d].append((A, p, len(hy) - 1))

        if has3:
            g3 = poly_gcd(S, poly_sub(j3, [0, 1], p), p)
            test_g_j(g3, 3)
        if has5:
            j4 = fm.powmod(j3, p)
            j5 = fm.powmod(j4, p)
            g5 = poly_gcd(S, poly_sub(j5, [0, 1], p), p)
            test_g_j(g5, 5)

    for d in (3, 5):
        found[d].sort()
    return even_checked, found


# ---------- Exact mod-p^3 Teichmuller lift & branch law ----------

def pmul3(a, b, h0, h1, mod):
    a0, a1, a2 = a
    b0, b1, b2 = b
    c0 = a0 * b0
    c1 = a0 * b1 + a1 * b0
    c2 = a0 * b2 + a1 * b1 + a2 * b0
    c3 = (a1 * b2 + a2 * b1) % mod
    c4 = (a2 * b2) % mod
    if c4:
        c2 -= c4 * h1
        c1 -= c4 * h0
    if c3:
        c1 -= c3 * h1
        c0 -= c3 * h0
    return (c0 % mod, c1 % mod, c2 % mod)


def ppow3(a, e, h0, h1, mod):
    r = (1, 0, 0)
    b = (a[0] % mod, a[1] % mod, a[2] % mod)
    while e:
        if e & 1:
            r = pmul3(r, b, h0, h1, mod)
        b = pmul3(b, b, h0, h1, mod)
        e >>= 1
    return r


def verify_cell_mod_p3(row):
    A = row["A"]
    p = row["p"]
    h0, h1 = row["h_irred"][0], row["h_irred"][1]
    assert row["h_irred"] == [h0, h1, 0, 1]
    # Verify h(x) = x^3 + h1*x + h0 is irreducible over F_p (no roots in F_p)
    assert all((x * x * x + h1 * x + h0) % p != 0 for x in range(p))
    p2, p3 = p * p, p * p * p
    g = tuple(row["g_canon_mod_p3"])
    assert g != (1, 0, 0) and (g[0] % p, g[1] % p, g[2] % p) != (1, 0, 0)
    assert ppow3(g, A, h0, h1, p3) == (1, 0, 0)

    # Enumerate all powers mod p
    pows_p = {}
    cur = (1, 0, 0)
    g_p = (g[0] % p, g[1] % p, g[2] % p)
    g_list = [None] * A
    for i in range(A):
        g_list[i] = cur
        if i > 0:
            pows_p[cur] = i
        cur = pmul3(cur, g_p, h0, h1, p)
    assert cur == (1, 0, 0)

    # Find all close3 pairs mod p and exact mod-p^3 valuations
    pairs = {}
    for i in range(1, A):
        gi = g_list[i]
        tgt = ((-1 - gi[0]) % p, (-gi[1]) % p, (-gi[2]) % p)
        j = pows_p.get(tgt)
        if j is not None:
            Gi = ppow3(g, i, h0, h1, p3)
            Gj = ppow3(g, j, h0, h1, p3)
            s0 = (Gi[0] + Gj[0] + 1) % p3
            s1 = (Gi[1] + Gj[1]) % p3
            s2 = (Gi[2] + Gj[2]) % p3
            if s0 == 0 and s1 == 0 and s2 == 0:
                v = 3
            elif s0 % p2 == 0 and s1 % p2 == 0 and s2 % p2 == 0:
                v = 2
            else:
                v = 1
            pairs[(i, j)] = v

    ol = sorted(k for k, v in pairs.items() if v >= 2)
    assert len(pairs) == row["c3"] == row["extra"]
    assert ol == [tuple(x) for x in row["overlift_pairs"]]
    assert len(ol) == 6

    # Single S_3 orbit check
    a0, b0 = ol[0]
    s3_orb = sorted({
        (a0, b0), (b0, a0),
        ((-a0) % A, (b0 - a0) % A), ((b0 - a0) % A, (-a0) % A),
        ((-b0) % A, (a0 - b0) % A), ((a0 - b0) % A, (-b0) % A),
    })
    assert ol == s3_orb

    # Check branch law, T/Tdeep sizes, D == <p>, subgroup/invariance, and histogram for ALL 6 over-lift pairs!
    H_p = sorted([1, p % A, (p * p) % A])
    m = row["m"]
    for a, b in ol:
        T_u = []
        Tdeep_u = []
        vals = []
        for (i, j), v in pairs.items():
            # Does (i, j) == (u*a, u*b) mod A for some u in U_A?
            u = (i * pow(a, -1, A)) % A
            if (u * b) % A == j:
                T_u.append(u)
                vals.append(v)
                if v >= 2:
                    Tdeep_u.append(u)
        assert len(T_u) == 3 * m == row["T_size"] == row["gcd"]
        assert len(Tdeep_u) == 3 == row["Tdeep_size"]
        # Subgroup & <p>-invariance check
        u0_inv = pow(Tdeep_u[0], -1, A)
        D = sorted((u * u0_inv) % A for u in Tdeep_u)
        assert D == H_p and len(D) == 3 == row["D_size"]
        T_set = set(T_u)
        assert all((u * p) % A in T_set for u in T_u)
        hist = dict(Counter(vals))
        assert hist == {1: 3 * (m - 1), 2: 3}
        v_p = sum(vals)
        assert v_p == 3 * m + 3 == row["v_p"]
        assert row["ratio"] == [m + 1, m]


# ---------- Exact CRT & modular resultant checks ----------

def find_prim_A_root(A, q):
    e = (q - 1) // A
    b = 2
    while True:
        g = pow(b, e, q)
        if g != 1:
            return g
        b += 1


def build_cosets_H6(A, p):
    half = (A - 1) // 2
    p_mod = p % A
    p2_mod = (p_mod * p_mod) % A
    seen = bytearray(half + 1)
    u0, u1, u2 = [], [], []
    for i in range(1, half + 1):
        if seen[i]:
            continue
        a1 = (i * p_mod) % A
        if a1 > half:
            a1 = A - a1
        a2 = (i * p2_mod) % A
        if a2 > half:
            a2 = A - a2
        seen[i] = seen[a1] = seen[a2] = 1
        u0.append(i)
        u1.append(a1)
        u2.append(a2)
    assert len(u0) == (A - 1) // 6
    return u0, u1, u2


def eval_N_Kplus_mod_q(A, q, u0, u1, u2):
    """Compute N = N_{K^+/Q}(3 + theta) mod q using Chebyshev T[i] = g^i + g^{-i} mod q."""
    g = find_prim_A_root(A, q)
    ginv = pow(g, A - 1, q)
    c = (g + ginv) % q
    half = (A - 1) // 2
    T = [0] * (half + 1)
    T[0] = 2
    T[1] = c
    t_prev2 = 2
    t_prev1 = c
    for i in range(2, half + 1):
        v = (c * t_prev1 - t_prev2) % q
        T[i] = v
        t_prev2 = t_prev1
        t_prev1 = v
    prod = 1
    for a0, a1, a2 in zip(u0, u1, u2):
        prod = (prod * (3 + T[a0] + T[a1] + T[a2])) % q
    return prod, g


def eval_pair_R_mod_q(A, q, g, a, b):
    """Compute Res(Phi_A(x), x^a + x^b + 1) = prod_{i=1}^{A-1} (1 + g^{i*a} + g^{i*b}) mod q directly."""
    ga = pow(g, a, q)
    gb = pow(g, b, q)
    xa = 1
    xb = 1
    prod = 1
    for _ in range(1, A):
        xa = (xa * ga) % q
        xb = (xb * gb) % q
        prod = (prod * (1 + xa + xb)) % q
    return prod


def eval_all6_pairs_mod_q(A, q, pairs6):
    """Evaluate Res(Phi_A(x), x^a + x^b + 1) mod q directly for ALL 6 explicit pairs using shared g^i table."""
    g = find_prim_A_root(A, q)
    gp = [1] * A
    cur = 1
    for i in range(1, A):
        cur = (cur * g) % q
        gp[i] = cur
    out = []
    for a, b in pairs6:
        ia = 0
        ib = 0
        prod = 1
        for _ in range(1, A):
            ia += a
            if ia >= A:
                ia -= A
            ib += b
            if ib >= A:
                ib -= A
            prod = (prod * (1 + gp[ia] + gp[ib])) % q
        out.append(prod)
    return out


def crt_tree(pairs):
    if len(pairs) == 1:
        return pairs[0]
    mid = len(pairs) // 2
    r1, m1 = crt_tree(pairs[:mid])
    r2, m2 = crt_tree(pairs[mid:])
    t = ((r2 - r1) * pow(m1, -1, m2)) % m2
    return r1 + m1 * t, m1 * m2


def collect_splitting_primes(A, start_val, count=None, target_bits=None):
    k = (start_val // (2 * A)) + 1
    qs = []
    bits = 0.0
    while True:
        q = 2 * k * A + 1
        if is_prime64(q):
            qs.append(q)
            bits += q.bit_length() - 1
            if count is not None and len(qs) >= count:
                break
            if target_bits is not None and bits >= target_bits:
                break
        k += 1
    return qs


def main():
    art_path = Path(__file__).resolve().parent / "rows_t2174.json.gz.b64"
    raw_b64 = art_path.read_bytes()
    art_sha = hashlib.sha256(raw_b64).hexdigest()
    assert art_sha == EXPECTED_ARTIFACT_SHA256, f"Artifact SHA mismatch: {art_sha}"
    data = json.loads(gzip.decompress(base64.b64decode(raw_b64)).decode("utf-8"))

    # Step 1: Enumerate grid independently
    cells, primes_p = enumerate_grid(2000, 1000000)
    grid_counts = {str(d): len(cells[d]) for d in (2, 3, 5, 6)}
    assert grid_counts == data["grid"]["cell_counts"]
    assert sum(len(v) for v in cells.values()) == 2242

    # Step 2: Exhaustive over-lift census across all 2,242 cells
    even_checked, found = exhaustive_overlift_scan(cells, primes_p)
    assert even_checked == 1134
    assert len(found[5]) == 0
    found_d3 = [(A, p) for A, p, deg in found[3]]
    assert all(deg == 6 for _, _, deg in found[3])
    artifact_cells = [(r["A"], r["p"]) for r in data["cells"]]
    assert found_d3 == artifact_cells and len(found_d3) == 12
    assert all(c in found_d3 for c in STATED_7)

    # Step 3 & 4: Exact mod-p^3 verification + exact integer resultant CRT & 6-pair invariance
    full_crt_reconstructed = 0
    full_direct_R_crt = 0
    fresh_prime_checks = 0
    all_pairs_equal_checks = 0
    stated_factorisations_ok = 0

    for row in data["cells"]:
        verify_cell_mod_p3(row)
        A = row["A"]
        p = row["p"]
        m = row["m"]
        cert = row["crt_cert"]

        # Decode exact integer N and reconstruct R = N^3
        N_val = int.from_bytes(base64.b64decode(cert["N_b64"]), "big")
        assert N_val.bit_length() == cert["N_bits"]
        # Proven AM-GM bound: 0 < N < 3^((A-1)/6) => 0 < R = N^3 < 3^((A-1)/2) < 3^(A-1)
        assert 0 < N_val < 3 ** ((A - 1) // 6)
        # Exact p-adic valuation directly on exact integer N (and hence R = N^3)
        pm1 = p ** (m + 1)
        assert N_val % pm1 == 0
        cof_N = N_val // pm1
        assert cof_N % p != 0
        # Exact A-adic residue
        assert N_val % A == pow(3, (A - 1) // 3, A)
        # Exact SHA-256 of decimal N and R = N^3
        N_str = str(N_val)
        assert len(N_str) == cert["N_digits"]
        assert hashlib.sha256(N_str.encode()).hexdigest() == cert["N_sha256"]
        R_val = N_val ** 3
        assert R_val.bit_length() == cert["R_bits"]
        R_str = str(R_val)
        assert len(R_str) == cert["R_digits"]
        assert hashlib.sha256(R_str.encode()).hexdigest() == cert["R_sha256"]

        # Verify the 3 stated exact factorisations
        if (A, p) == (307, 17):
            assert R_val == (17 ** 21) * (474911 ** 3)
            stated_factorisations_ok += 1
        elif (A, p) == (409, 53):
            assert R_val == (53 ** 15) * 19958936719974167062948561055569
            assert cof_N == 27125586289
            stated_factorisations_ok += 1
        elif (A, p) == (1093, 151):
            cof_R = R_val // (151 ** 18)
            assert R_val == (151 ** 18) * cof_R and cof_R % 151 != 0 and len(str(cof_R)) == 114
            stated_factorisations_ok += 1

        u0, u1, u2 = build_cosets_H6(A, p)
        pairs6 = [tuple(x) for x in row["overlift_pairs"]]

        # Full from-scratch CRT reconstruction for ALL 8 cells with A <= 32,611 (all 7 stated + (32611, 1741))
        if A <= 32611:
            # Reconstruct N from scratch with prod q > 2 * 3^((A-1)/6) (and for A<=11317 even > 2*3^((A-1)/3))
            bound_exp = (A - 1) // 3 if A <= 11317 else (A - 1) // 6
            target_bits = bound_exp * 1.584962500721156 + 4.0
            qs = collect_splitting_primes(A, 1 << 60, target_bits=target_bits)
            crt_pairs = []
            for q in qs:
                rn, _ = eval_N_Kplus_mod_q(A, q, u0, u1, u2)
                crt_pairs.append((rn, q))
            N_rec, M_rec = crt_tree(crt_pairs)
            assert M_rec > 2 * (3 ** bound_exp)
            assert N_rec == N_val
            full_crt_reconstructed += 1

            # Also full direct R CRT exceeding 2 * 3^(A-1) without assuming R=N^3 for the 3 stated factorised cells!
            if A <= 1093:
                qs_R = collect_splitting_primes(A, 1 << 60, target_bits=(A - 1) * 1.584962500721156 + 4.0)
                r_pairs = []
                for q in qs_R:
                    g = find_prim_A_root(A, q)
                    rr = eval_pair_R_mod_q(A, q, g, 1, (p + 1) % A)
                    r_pairs.append((rr, q))
                R_rec, M_R = crt_tree(r_pairs)
                assert M_R > 2 * (3 ** (A - 1))
                assert R_rec == R_val
                full_direct_R_crt += 1

        # Fresh splitting-prime checks (start at 2^62, completely disjoint from offline 2^61 CRT primes!)
        n_fresh = 4 if A > 32611 else 2
        fresh_qs = collect_splitting_primes(A, 1 << 62, count=n_fresh)
        for q in fresh_qs:
            rn, _ = eval_N_Kplus_mod_q(A, q, u0, u1, u2)
            assert rn == N_val % q
            fresh_prime_checks += 1

        # Direct evaluation of ALL 6 explicit over-lift pairs mod a fresh splitting prime
        q_pairs = fresh_qs[0]
        r_mod_q = pow(N_val % q_pairs, 3, q_pairs)
        vals6 = eval_all6_pairs_mod_q(A, q_pairs, pairs6)
        assert len(vals6) == 6 and all(v == r_mod_q for v in vals6)
        all_pairs_equal_checks += 6

    summary = {
        "task": "T-2174",
        "verdict": "supports",
        "artifact_sha256": art_sha,
        "grid_counts": grid_counts,
        "total_cells": 2242,
        "even_d_unconditional_checked": even_checked,
        "overlift_cells_by_d": {"2": 0, "3": 12, "5": 0, "6": 0},
        "stated_7_verified": 7,
        "new_overlift_cells": [list(c) for c in found_d3 if c not in STATED_7],
        "total_overlift_cells": 12,
        "total_overlift_pairs": 72,
        "branch_law_pass": 12,
        "subgroup_invariance_failures": 0,
        "exact_v_p_match_all_12": 12,
        "amgm_bound_pass_all_12": 12,
        "stated_3_factorisations_exact": stated_factorisations_ok,
        "verifier_full_crt_cells": full_crt_reconstructed,
        "verifier_direct_R_full_crt_cells": full_direct_R_crt,
        "offline_full_crt_M_gt_2x3_Am1_cells": 12,
        "fresh_splitting_prime_checks": fresh_prime_checks,
        "direct_all_pairs_equal_checks": all_pairs_equal_checks,
        "exact_N_sha256_prefix": {
            f"{r['A']}_{r['p']}": r["crt_cert"]["N_sha256"][:12] for r in data["cells"]
        },
        "idealisation": "uniform_independent_unit_only_no_o_sqrt_r_claim",
    }
    print(json.dumps(summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
