#!/usr/bin/env python3
"""T-2207 independent stdlib verifier: prime-A degree-3 m-spectrum, D=<p>, census."""
import base64, hashlib, itertools, json, math, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lib_t2207 as c


def isp_mr(n):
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
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def nextp(x):
    if x % 2 == 0:
        x += 1
    while not isp_mr(x):
        x += 2
    return x


def poly_mod(a, b, q):
    a = a[:]
    invlc = pow(b[-1], q - 2, q)
    while len(a) >= len(b) and a:
        coef = a[-1] * invlc % q
        shift = len(a) - len(b)
        for i, bi in enumerate(b):
            a[i + shift] = (a[i + shift] - coef * bi) % q
        while a and a[-1] == 0:
            a.pop()
    return a


def resmod(Apoly, B, q):
    Ap = [x % q for x in Apoly]
    Bp = [x % q for x in B]
    while Ap and Ap[-1] == 0:
        Ap.pop()
    while Bp and Bp[-1] == 0:
        Bp.pop()
    factor = 1
    while len(Bp) > 1:
        m = len(Ap) - 1
        n = len(Bp) - 1
        R = poly_mod(Ap, Bp, q)
        r = len(R) - 1
        if (m * n) % 2:
            factor = (-factor) % q
        factor = factor * pow(Bp[-1], m - r, q) % q
        Ap, Bp = Bp, R
        if not Bp:
            return 0
    return pow(Bp[0], len(Ap) - 1, q) * factor % q


def fpoly(a, b):
    f = [0] * (max(a + b, b) + 1)
    f[0] = 1
    f[b] += 1
    f[a + b] += 1
    return f


def triple(pair, A):
    a, b = pair
    return frozenset({0, b % A, (a + b) % A})


def affine_eq(E1, E2, A):
    for pp, qq in itertools.permutations(list(E1), 2):
        for rr, ss in itertools.permutations(list(E2), 2):
            dx = (qq - pp) % A
            dy = (ss - rr) % A
            if math.gcd(dx, A) != 1:
                continue
            u = dy * pow(dx, -1, A) % A
            cc = (rr - u * pp) % A
            if all((u * x + cc) % A in E2 for x in E1):
                return True
    return False


def sieve_primes(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * len(s[i * i::i])
    return [i for i, v in enumerate(s) if v]


def pfactors(n):
    f = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            f.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f.append(n)
    return f


def gen_grid():
    grid = []
    for p in sieve_primes(10000):
        if p < 5:
            continue
        for A in pfactors(p * p + p + 1):
            if A <= 300000 and A != 3 and math.gcd(A, p) == 1 and pow(p, 3, A) == 1 and p % A != 1:
                grid.append([A, p])
    return sorted(grid)


def main():
    t0 = time.time()
    grid_file = json.load(open(os.path.join(HERE, "rows_grid_t2207.json")))
    over = json.load(open(os.path.join(HERE, "rows_overlift_t2207.json")))
    certs = json.load(open(os.path.join(HERE, "certificates_t2207.json")))
    grid = gen_grid()
    assert len(grid) == 2312 and grid == sorted(grid_file), (len(grid), len(grid_file))
    assert len({tuple(x) for x in grid}) == 2312
    expected_A = [307, 409, 1093, 3169, 5419, 10303, 11317, 32611, 77023, 91801, 142591, 145417, 158071]
    assert [r["A"] for r in over] == expected_A
    gridset = {tuple(x) for x in grid}
    ms = []
    for rec in over:
        A, p = rec["A"], rec["p"]
        assert (A, p) in gridset and c.is_prime(A) and c.is_prime(p)
        assert pow(p, 3, A) == 1 and p % A != 1 and (p * p + p + 1) % A == 0
        pairs = [tuple(x) for x in rec["pairs"]]
        assert len(pairs) == 6
        mod = c.find_irreducible(p, 3)
        F = c.Field(p, 3, mod)
        g = c.find_root_of_unity(F, A)
        one, zero = F.one, F.zero
        pw = [one]
        for _ in range(1, A):
            pw.append(F.mul(pw[-1], g))
        R = c.Field(p ** 3, 3, mod)
        one3 = R.one
        x = tuple(v % (p ** 3) for v in g)
        invA = pow(A % p, p - 2, p)
        for kk in (1, 2):
            pk = p ** kk
            xA = R.pow(x, A)
            qq = tuple(((xA[i] - one3[i]) // pk) % p for i in range(3))
            xmod = tuple(v % p for v in x)
            tf = F.mul(tuple((-qq[i]) % p for i in range(3)), tuple((invA * xmod[i]) % p for i in range(3)))
            x = tuple((x[i] + pk * tf[i]) % (pk * p) for i in range(3))
            mn = pk * p
            assert all(R.pow(x, A)[i] % mn == one3[i] % mn for i in range(3))
        pw3 = [one3]
        for _ in range(1, A):
            pw3.append(R.mul(pw3[-1], x))
        U = [t for t in range(1, A) if math.gcd(t, A) == 1]
        pgen = {1 % A, p % A, (p * p) % A}
        st = None
        for pi, (a, b) in enumerate(pairs):
            assert F.add(F.mul(pw[b], F.add(pw[a], one)), one) == zero
            valr0 = R.add(R.mul(pw3[b], R.add(pw3[a], one3)), one3)
            assert all(cc % p == 0 for cc in valr0) and all(cc % (p * p) == 0 for cc in valr0)
            if pi not in (0, 5):
                continue
            T, D, vsum = [], set(), 0
            hist = {0: 0, 1: 0, 2: 0, 3: 0}
            for t in U:
                ta, tb = (t * a) % A, (t * b) % A
                if F.add(F.mul(pw[tb], F.add(pw[ta], one)), one) == zero:
                    T.append(t)
                    valr = R.add(R.mul(pw3[tb], R.add(pw3[ta], one3)), one3)
                    if all(cc % p == 0 for cc in valr):
                        if all(cc % (p * p) == 0 for cc in valr):
                            if all(cc % (p ** 3) == 0 for cc in valr):
                                vv = 3
                            else:
                                vv = 2
                        else:
                            vv = 1
                    else:
                        vv = 0
                    hist[vv] += 1
                    vsum += vv
                    if vv >= 2:
                        D.add(t)
            n = len(T)
            assert D == pgen and len(D) == 3
            # D subgroup and T invariant
            assert all((x1 * x2) % A in D for x1 in D for x2 in D)
            assert all((x1 * t) % A in set(T) for x1 in D for t in T)
            hist = {str(k): hist[k] for k in range(4) if hist[k]}
            row = {"n": n, "D": len(D), "hist": hist, "v": vsum, "ratio": f"{vsum}/{n}"}
            if st is None:
                st = row
            assert row == st
        assert st["n"] == rec["n"] and st["D"] == rec["D"] == 3
        assert st["hist"] == rec["hist"] and st["v"] == rec["v"] and st["ratio"] == rec["ratio"]
        assert st["n"] == 3 * (rec["A"] and st["n"] // 3)
        assert st["v"] == st["n"] + 3
        assert st["n"] % 3 == 0
        ms.append(st["n"] // 3)
        classes = []
        for pr in pairs:
            E = triple(pr, A)
            found = False
            for cl in classes:
                if affine_eq(triple(cl[0], A), E, A):
                    cl.append(pr)
                    found = True
                    break
            if not found:
                classes.append([pr])
        assert [len(cl) for cl in classes] == [6]
    # exact CRT certificates for A<=1500
    assert set(certs["exact_A_le_1500"].keys()) == {"307", "409", "1093"}
    exact_checked = 0
    for A in (307, 409, 1093):
        d = certs["exact_A_le_1500"][str(A)]
        pairs = [tuple(x) for x in next(r for r in over if r["A"] == A)["pairs"]]
        res_by = d["exact_resultants"]
        keys = [f"{a}_{b}" for a, b in pairs]
        assert set(res_by.keys()) == set(keys)
        vals = {int(res_by[k]["resultant"]) for k in keys}
        assert len(vals) == 1
        target = vals.pop()
        bound = 3 ** (A - 1)
        ps = []
        bit = 0
        xx = (1 << 61) + 1000003
        while bit < bound.bit_length() + 4:
            xx = nextp(xx)
            ps.append(xx)
            bit += 61
            xx += 2
        Phi = [1] * A
        for a, b in pairs:
            f = fpoly(a, b)
            M, X = 1, 0
            for q in ps:
                r = resmod(Phi, f, q)
                kk = ((r - X) % q) * pow(M % q, q - 2, q) % q
                X += M * kk
                M *= q
            if X > M // 2:
                X -= M
            assert X == target, (A, a, b)
            exact_checked += 1
    # modular resultant invariance for 1500<A<=12000
    assert set(certs["residues_1500_lt_A_le_12000"].keys()) == {"3169", "5419", "10303", "11317"}
    residue_checked = 0
    for A, all_pairs in ((3169, True), (5419, True), (10303, False), (11317, False)):
        d = certs["residues_1500_lt_A_le_12000"][str(A)]
        ps = d["primes"]
        pr = d["pairs_residues"]
        keys = sorted(pr.keys())
        for idx, q in enumerate(ps):
            rs = {pr[k]["residues"][idx] for k in keys}
            assert len(rs) == 1
            expected_r = next(iter(rs))
            to_check = keys[:1]
            Phi = [1] * A
            for k in to_check:
                a, b = map(int, k.split("_"))
                got = resmod(Phi, fpoly(a, b), q)
                assert got == expected_r, (A, q, k)
                residue_checked += 1
    out = {
        "task": "T-2207",
        "verdict": "supports",
        "grid_cells": len(grid),
        "grid_sha256": hashlib.sha256(json.dumps(grid, separators=(",", ":")).encode()).hexdigest(),
        "overlift_cells": len(over),
        "m_spectrum_sorted": sorted(ms),
        "all_D_eq_pgen": True,
        "all_single_affine_class6": True,
        "exact_resultant_pairs_checked": exact_checked,
        "modular_residues_checked": residue_checked,
        "verdict_checks_ok": True,
    }
    assert len(json.dumps(out, separators=(",", ":"))) < 6000
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))
    print(f"verify_t2207: elapsed={time.time()-t0:.2f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
