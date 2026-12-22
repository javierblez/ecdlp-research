#!/usr/bin/env python3
"""
T-7386: Genus-character bipartiteness and Ramanujan-envelope scaling in
Cl(D) small-prime l-isogeny Cayley graphs (pure Python stdlib).

Deterministically (seed 723101) constructs 40 certified ordinary prime-order
elliptic curves E/F_p with p in [2^14, 2^19], fundamental discriminant
D = t^2 - 4p, class number h(D) in [60, 350], and computes exact Cl(D)
Cayley spectra for k in {6, 10, 14} via finite-abelian-group character DFT.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 723101
N_CURVES = 40
KS = (6, 10, 14)
P_LO = 1 << 14
P_HI = 1 << 19
# Deterministic sub-window inside the required [2^14, 2^19] interval keeps
# the pure-Python point-counting search comfortably under the time budget.
P_GEN_LO = 1 << 15
P_GEN_HI = 1 << 16


# ---------------------------------------------------------------------------
# Basic number theory
# ---------------------------------------------------------------------------

def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(math.isqrt(n)) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


SMALL_PRIMES = primes_upto(2000)


def is_prime_small(n):
    if n < 2:
        return False
    for q in SMALL_PRIMES:
        if q * q > n:
            return True
        if n % q == 0:
            return n == q
    return True


def next_prime_from(n):
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime_small(n):
        n += 2
    return n


def is_squarefree(n):
    n = abs(n)
    for q in SMALL_PRIMES:
        q2 = q * q
        if q2 > n:
            break
        if n % q2 == 0:
            return False
    return True


def factor_int(n):
    f = {}
    for q in SMALL_PRIMES:
        if q * q > n:
            break
        while n % q == 0:
            f[q] = f.get(q, 0) + 1
            n //= q
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def egcd(a, b):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


# ---------------------------------------------------------------------------
# Binary quadratic forms and ideal multiplication in O_D
# ---------------------------------------------------------------------------

def reduce_form(a, b, c):
    """Lagrange reduction of a primitive positive definite form."""
    D = b * b - 4 * a * c
    while True:
        r = b % (2 * a)
        if r > a:
            r -= 2 * a
        if r != b:
            b = r
            c = (b * b - D) // (4 * a)
        if a > c or (a == c and b < 0):
            a, b, c = c, -b, a
            continue
        if (abs(b) == a or a == c) and b < 0:
            b = -b
            c = (b * b - D) // (4 * a)
            continue
        return (a, b, c)


def compose_forms(f1, f2):
    """
    Gauss composition of primitive positive definite forms of the same
    discriminant D < 0.  Implemented by multiplying the corresponding
    ideals (a, omega - (1-b)/2) in O_D via a 2x2 Hermite normal form.
    """
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    D = b1 * b1 - 4 * a1 * c1
    f = (1 - D) // 4
    m1 = (1 - b1) // 2
    m2 = (1 - b2) // 2
    s = (b1 + b2) // 2
    # Generators of the product ideal as (x, y) for x + y*omega.
    vecs = (
        (a1 * a2, 0),
        (-a1 * m2, a1),
        (-a2 * m1, a2),
        (m1 * m2 - f, s),
    )
    # Find a lattice vector (vx, g) with g = gcd of all y-coordinates.
    g = 0
    vx = 0
    for x, y in vecs:
        if y == 0:
            continue
        if g == 0:
            if y > 0:
                g, vx = y, x
            else:
                g, vx = -y, -x
        else:
            gg, u, v = egcd(g, y)
            vx = u * vx + v * x
            g = gg
    if g == 0:
        raise ValueError("degenerate composition")
    # Pure x-vectors in the product lattice.
    A = 0
    for x, y in vecs:
        pure = x - (y // g) * vx
        A = math.gcd(A, abs(pure))
    if A == 0:
        A = 1
    assert A * g == a1 * a2
    assert vx % g == 0
    Ap = A // g
    Bp = (vx // g) % Ap
    # Primitive ideal basis (Ap, 0), (Bp, 1) = (Ap, omega - m) with m=-Bp.
    b3 = (1 + 2 * Bp) % (2 * Ap)
    c3 = (b3 * b3 - D) // (4 * Ap)
    return reduce_form(Ap, b3, c3)


def reduced_forms(D):
    """All reduced primitive positive definite forms of discriminant D < 0."""
    forms = []
    amax = math.isqrt((-D) // 3)
    while 3 * (amax + 1) * (amax + 1) <= -D:
        amax += 1
    while 3 * amax * amax > -D:
        amax -= 1
    for a in range(1, amax + 1):
        for b in range(-a, a + 1):
            num = b * b - D
            if num % (4 * a):
                continue
            c = num // (4 * a)
            if c < a:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            forms.append((a, b, c))
    return forms


def class_number(D):
    return len(reduced_forms(D))


def inv_form(f):
    a, b, c = f
    return reduce_form(a, -b, c)


def splitting_prime_form(D, l):
    """Reduced form class of a prime ideal of norm l (l odd, (D/l)=1)."""
    if D % l == 0:
        return None
    if pow(D % l, (l - 1) // 2, l) != 1:
        return None
    # Small square root of D mod l.
    root = None
    for r in range(1, l):
        if (r * r - D) % l == 0:
            root = r
            break
    if root is None:
        return None
    b = root if root % 2 == 1 else l - root
    if b % 2 == 0:
        b += l
    if b > l:
        b -= 2 * l
    c = (b * b - D) // (4 * l)
    return reduce_form(l, b, c)


# ---------------------------------------------------------------------------
# Elliptic curve point counting and deterministic curve construction
# ---------------------------------------------------------------------------

def legendre_table(p):
    leg = [-1] * p
    leg[0] = 0
    for i in range(1, (p + 1) // 2):
        leg[(i * i) % p] = 1
    return leg


def point_count(p, a, b, leg, cubes):
    S = 0
    for x in range(p):
        S += leg[(cubes[x] + a * x + b) % p]
    return p + 1 + S


def poly_mul_mod3(x, y, a, b, p):
    # Multiply two degree < 3 polynomials modulo t^3 + a*t + b over F_p.
    x0, x1, x2 = x
    y0, y1, y2 = y
    c0 = x0 * y0
    c1 = x0 * y1 + x1 * y0
    c2 = x0 * y2 + x1 * y1 + x2 * y0
    c3 = x1 * y2 + x2 * y1
    c4 = x2 * y2
    r0 = (c0 - b * c3) % p
    r1 = (c1 - a * c3 - b * c4) % p
    r2 = (c2 - a * c4) % p
    return (r0, r1, r2)


def poly_gcd(f, g, p):
    # f, g lists low-to-high degree, trim trailing zeros.
    def trim(v):
        while v and v[-1] % p == 0:
            v.pop()
        return v
    f = trim([c % p for c in f])
    g = trim([c % p for c in g])
    while g:
        # f = q*g + r
        f = f[:]
        while len(f) >= len(g):
            coef = f[-1] * pow(g[-1], p - 2, p) % p
            shift = len(f) - len(g)
            for i in range(len(g)):
                f[shift + i] = (f[shift + i] - coef * g[i]) % p
            trim(f)
        f, g = g, f
    return f


def cubic_has_no_root(p, a, b):
    # For nonsingular y^2 = x^3 + a*x + b, #E is odd iff the cubic has no root.
    # Check irreducibility of t^3 + a*t + b via gcd(t^p - t, f).
    res = (1, 0, 0)
    base = (0, 1, 0)
    e = p
    while e:
        if e & 1:
            res = poly_mul_mod3(res, base, a, b, p)
        e >>= 1
        if e:
            base = poly_mul_mod3(base, base, a, b, p)
    # t^p - t = (res0, res1-1, res2)
    g = poly_gcd([b, a, 0, 1], [res[0], (res[1] - 1) % p, res[2]], p)
    return len(g) == 1


def generate_curves():
    rng = random.Random(SEED)
    curves = []
    seen_D = set()
    tried = 0
    counted = 0
    primes_tried = 0
    p = None
    leg = None
    cubes = None
    for _attempt in range(200000):
        if p is None:
            p = next_prime_from(rng.randrange(P_GEN_LO, P_GEN_HI))
            leg = legendre_table(p)
            cubes = [(x * x % p) * x % p for x in range(p)]
            primes_tried += 1
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        tried += 1
        # Cheap rejection of even-order curves (about 2/3 of all curves).
        if not cubic_has_no_root(p, a, b):
            continue
        counted += 1
        r = point_count(p, a, b, leg, cubes)
        if not is_prime_small(r):
            continue
        t = p + 1 - r
        D = t * t - 4 * p
        if D >= 0:
            continue
        if D % 4 != 1:
            continue
        if not is_squarefree(D):
            continue
        if D in seen_D:
            continue
        h = class_number(D)
        if h < 60 or h > 350:
            continue
        seen_D.add(D)
        curves.append({
            "p": p, "a": a, "b": b, "r": r, "t": t, "D": D, "h": h,
        })
        # Start a fresh random prime after each accepted curve.
        p = None
        if len(curves) >= N_CURVES:
            break
    return curves, tried, counted, primes_tried


# ---------------------------------------------------------------------------
# Class group decomposition, characters and spectra
# ---------------------------------------------------------------------------

def pow_form(f, n, compose, ident):
    result = ident
    base = f
    while n > 0:
        if n & 1:
            result = compose(result, base)
        n >>= 1
        if n:
            base = compose(base, base)
    return result


def element_order(f, group_order, p, compose, ident):
    """Order of f in a p-group of order group_order = p^e."""
    order = group_order
    while order > 1 and pow_form(f, order // p, compose, ident) == ident:
        order //= p
    return order


def decompose_group(forms, ident, compose, h):
    """
    Return basis elements g_1..g_r with orders o_1..o_r such that
    Cl(D) = <g_1> x ... x <g_r>, plus the coordinate of every form.
    """
    factors = factor_int(h)
    bases = []
    orders = []
    for p, e in sorted(factors.items()):
        pe = p ** e
        # p-Sylow subgroup of order p^e.
        Gp = [f for f in forms if pow_form(f, pe, compose, ident) == ident]
        assert len(Gp) == pe
        ord_map = {f: element_order(f, pe, p, compose, ident) for f in Gp}
        H = {ident}
        H_list = [ident]
        total = 1
        while total < pe:
            best = None
            best_ord = 0
            for x in Gp:
                if x in H:
                    continue
                o = ord_map[x]
                if o <= best_ord:
                    continue
                # In a p-group, <x> \cap H is trivial iff x^(o/p) not in H.
                if pow_form(x, o // p, compose, ident) in H:
                    continue
                best = x
                best_ord = o
            assert best is not None, "no direct-factor element found"
            bases.append(best)
            orders.append(best_ord)
            # Enumerate <best> and extend H = H x <best>.
            powers = [ident]
            for _ in range(1, best_ord):
                powers.append(compose(powers[-1], best))
            new_list = []
            for hv in H_list:
                for pv in powers:
                    new_list.append(compose(hv, pv))
            H_list = new_list
            H = set(H_list)
            total *= best_ord
            assert len(H) == total
        assert total == pe
    # Build a bijective coordinate map for the whole group.
    r = len(bases)
    base_powers = []
    for g, o in zip(bases, orders):
        pw = [ident]
        for _ in range(1, o):
            pw.append(compose(pw[-1], g))
        base_powers.append(pw)
    items = [((0,) * r, ident)]
    for idx, (o, pw) in enumerate(zip(orders, base_powers)):
        new_items = []
        for coord, form in items:
            for z in range(o):
                c = list(coord)
                c[idx] = z
                new_items.append((tuple(c), compose(form, pw[z])))
        items = new_items
    assert len(items) == h
    coord_of = {}
    for coord, form in items:
        assert form not in coord_of
        coord_of[form] = coord
    assert len(coord_of) == h
    # Verify direct-product orders multiply to h.
    prod = 1
    for o in orders:
        prod *= o
    assert prod == h
    return bases, orders, coord_of


def group_order_and_generators(D, k_max=14):
    forms = reduced_forms(D)
    h = len(forms)
    ident = reduce_form(1, 1, (1 - D) // 4)
    assert ident in forms
    memo = {}

    def compose(f1, f2):
        key = (f1, f2)
        val = memo.get(key)
        if val is None:
            val = compose_forms(f1, f2)
            memo[key] = val
        return val

    # First k_max odd primes splitting in Q(sqrt(D)), l not dividing D.
    gens = []
    for l in SMALL_PRIMES:
        if l == 2:
            continue
        if (D % l) != 0 and pow(D % l, (l - 1) // 2, l) == 1:
            f = splitting_prime_form(D, l)
            if f is not None:
                gens.append((l, f))
        if len(gens) >= k_max:
            break
    assert len(gens) >= k_max

    bases, orders, coord_of = decompose_group(forms, ident, compose, h)
    r = len(bases)
    gen_ls = [l for l, _ in gens]
    gen_forms = [f for _, f in gens]
    gen_coords = [coord_of[f] for f in gen_forms]

    # Internal group-axiom and coordinate-map verification.
    for f in forms:
        assert compose(f, ident) == f
        assert compose(f, inv_form(f)) == ident
    lrng = random.Random((abs(D) * 1000003 + 17) & 0xFFFFFFFF)
    for _ in range(40):
        f1 = forms[lrng.randrange(h)]
        f2 = forms[lrng.randrange(h)]
        f3 = forms[lrng.randrange(h)]
        assert compose(compose(f1, f2), f3) == compose(f1, compose(f2, f3))
        c1 = coord_of[f1]
        c2 = coord_of[f2]
        csum = tuple((c1[t] + c2[t]) % orders[t] for t in range(r))
        assert coord_of[compose(f1, f2)] == csum
    for l, f in gens:
        a, b, c = f
        assert b * b - 4 * a * c == D
        assert (D % l) != 0 and pow(D % l, (l - 1) // 2, l) == 1

    return {
        "forms": forms, "h": h, "ident": ident, "compose": compose,
        "bases": bases, "orders": orders, "coord_of": coord_of,
        "gen_ls": gen_ls, "gen_forms": gen_forms, "gen_coords": gen_coords,
    }


def char_tuple_iter(orders):
    r = len(orders)
    j = [0] * r
    if r == 0:
        yield ()
        return
    while True:
        yield tuple(j)
        idx = 0
        while idx < r:
            j[idx] += 1
            if j[idx] < orders[idx]:
                break
            j[idx] = 0
            idx += 1
        if idx == r:
            return


def analyze_spectra(group, ks=KS):
    orders = group["orders"]
    gen_coords = group["gen_coords"]
    h = group["h"]
    r = len(orders)
    kmax = max(ks)

    # Precompute phase contributions for each generator coordinate.
    spectra = {k: [] for k in ks}
    lam_by_k = {k: [] for k in ks}
    # Leading character is j=(0,...,0); record its index separately.
    char_index = 0
    for j in char_tuple_iter(orders):
        phases = []
        for i in range(kmax):
            c = gen_coords[i]
            ph = 0.0
            for t in range(r):
                if c[t]:
                    ph += j[t] * c[t] * (2.0 * math.pi / orders[t])
            phases.append(ph)
        pref = [0.0] * (kmax + 1)
        for i in range(kmax):
            pref[i + 1] = pref[i] + math.cos(phases[i])
        for k in ks:
            lam = pref[k] / k
            spectra[k].append((char_index, lam))
        char_index += 1
    assert char_index == h

    results = {}
    # Identify the trivial character as the unique order-1 character (first tuple),
    # which is generated first by char_tuple_iter.
    for k in ks:
        vals = spectra[k]
        # Exclude index 0 = trivial character (eigenvalue 1).
        nontriv = [lam for idx, lam in vals if idx != 0]
        lead = [lam for idx, lam in vals if idx == 0][0]
        assert abs(lead - 1.0) < 1e-12
        rho2 = max(abs(x) for x in nontriv)
        lam_min = min(lam for _, lam in vals)
        # Plancherel / orthogonality sanity checks on the character spectrum.
        mult = {}
        gforms = group["gen_forms"]
        for i in range(k):
            for z in (gforms[i], inv_form(gforms[i])):
                mult[z] = mult.get(z, 0) + 1
        exp_sum = h * mult.get(group["ident"], 0) / (2.0 * k)
        exp_sq = h * sum(m * m for m in mult.values()) / (4.0 * k * k)
        got_sum = sum(lam for _, lam in vals)
        got_sq = sum(lam * lam for _, lam in vals)
        assert abs(got_sum - exp_sum) < 1e-7
        assert abs(got_sq - exp_sq) < 1e-7
        assert all(-1.0 - 1e-9 <= lam <= 1.0 + 1e-9 for _, lam in vals)
        results[k] = {
            "rho2": rho2,
            "lambda_min": lam_min,
            "spectral_bipartite": abs(lam_min + 1.0) < 1e-8,
            "eigenvalues": vals,
        }
    return results


def quadratic_genus_witnesses(group, ks=KS):
    """
    Enumerate all quadratic characters (order dividing 2) of Cl(D) via
    the direct-product basis, and check which take value -1 on all first k
    generators.  Return dict k -> list of masks/coordinates.
    """
    orders = group["orders"]
    gen_coords = group["gen_coords"]
    r = len(orders)
    even_idx = [t for t in range(r) if orders[t] % 2 == 0]
    witnesses = {k: [] for k in ks}
    total_quad = 1 << len(even_idx)
    for mask in range(total_quad):
        selected = [even_idx[b] for b in range(len(even_idx)) if (mask >> b) & 1]
        # character value on generator i is (-1)^(sum_{t in selected} c_i[t])
        signs = []
        for i in range(max(ks)):
            parity = 0
            c = gen_coords[i]
            for t in selected:
                parity += c[t]
            signs.append(-1 if parity & 1 else 1)
        for k in ks:
            if all(s == -1 for s in signs[:k]):
                witnesses[k].append(mask)
    return witnesses, total_quad


def connected_check(group, k):
    """Check whether the first k generators generate the whole class group."""
    orders = group["orders"]
    gen_coords = group["gen_coords"]
    h = group["h"]
    r = len(orders)
    seen = {tuple(0 for _ in range(r))}
    frontier = [tuple(0 for _ in range(r))]
    gens = [gen_coords[i] for i in range(k)]
    while frontier:
        new_frontier = []
        for c in frontier:
            for g in gens:
                nc = tuple((c[t] + g[t]) % orders[t] for t in range(r))
                if nc not in seen:
                    seen.add(nc)
                    new_frontier.append(nc)
        frontier = new_frontier
        if len(seen) == h:
            return True
    return len(seen) == h


def mixing_time(group, k, threshold=0.05, max_t=250):
    forms = group["forms"]
    h = group["h"]
    ident = group["ident"]
    compose = group["compose"]
    gen_forms = group["gen_forms"]
    idx = {f: i for i, f in enumerate(forms)}
    neighbors = [[] for _ in range(h)]
    gen_sets = []
    for gi in range(k):
        s = gen_forms[gi]
        gen_sets.append((s, inv_form(s)))
    for i, f in enumerate(forms):
        row = neighbors[i]
        for s, sinv in gen_sets:
            row.append(idx[compose(f, s)])
            row.append(idx[compose(f, sinv)])
    v = [0.0] * h
    v[idx[ident]] = 1.0
    uniform = 1.0 / h
    deg = 2 * k
    for t in range(1, max_t + 1):
        nv = [0.0] * h
        for x in range(h):
            val = v[x]
            if val == 0.0:
                continue
            share = val / deg
            for y in neighbors[x]:
                nv[y] += share
        tv = 0.5 * sum(abs(nv[x] - uniform) for x in range(h))
        v = nv
        if tv <= threshold:
            return t
    return None


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    curves, tried, counted, primes_tried = generate_curves()
    assert len(curves) == N_CURVES
    gen_time = time.time() - t0

    per_curve = []
    for ci, c in enumerate(curves):
        D = c["D"]
        group = group_order_and_generators(D, k_max=max(KS))
        assert group["h"] == c["h"]
        spectra = analyze_spectra(group, KS)
        witnesses, total_quad = quadratic_genus_witnesses(group, KS)
        connected = {k: connected_check(group, k) for k in KS}
        mix = {k: mixing_time(group, k) for k in KS}
        rec = {
            "p": c["p"], "a": c["a"], "b": c["b"], "r": c["r"], "t": c["t"],
            "D": D, "h": c["h"], "generator_primes": group["gen_ls"],
            "group_orders": group["orders"],
            "total_quadratic_characters": total_quad,
            "by_k": {},
        }
        for k in KS:
            w = witnesses[k]
            rho2 = spectra[k]["rho2"]
            rho_ram = 2.0 * math.sqrt(2 * k - 1) / (2 * k)
            rec["by_k"][str(k)] = {
                "connected": connected[k],
                "rho2": rho2,
                "rho_ram": rho_ram,
                "ratio": rho2 / rho_ram,
                "lambda_min": spectra[k]["lambda_min"],
                "spectral_bipartite": spectra[k]["spectral_bipartite"],
                "quadratic_witness_count": len(w),
                "quadratic_witness_masks": w,
                "bipartite": len(w) > 0,
                "mixing_time": mix[k],
            }
        per_curve.append(rec)

    summary = {}
    k_bip_counts = {}
    for k in KS:
        key = str(k)
        recs = [r["by_k"][key] for r in per_curve]
        bip = [i for i, x in enumerate(recs) if x["bipartite"]]
        spec_bip = [i for i, x in enumerate(recs) if x["spectral_bipartite"]]
        k_bip_counts[k] = len(bip)
        rho2s = [x["rho2"] for x in recs]
        ratios = [x["ratio"] for x in recs]
        lambdas = [x["lambda_min"] for x in recs]
        mixes = [x["mixing_time"] for x in recs if x["mixing_time"] is not None]
        summary[key] = {
            "k": k,
            "connected_count": sum(1 for x in recs if x["connected"]),
            "bipartite_count": len(bip),
            "spectral_bipartite_count": len(spec_bip),
            "bipartite_curve_indices": bip,
            "median_rho2": statistics.median(rho2s),
            "median_ratio": statistics.median(ratios),
            "median_lambda_min": statistics.median(lambdas),
            "min_lambda_min": min(lambdas),
            "rho_ram": recs[0]["rho_ram"],
            "mix_defined_count": len(mixes),
            "median_mixing_time": statistics.median(mixes) if mixes else None,
            "max_mixing_time": max(mixes) if mixes else None,
        }
        if bip:
            summary[key]["bipartite_details"] = [
                {
                    "curve_index": i,
                    "D": per_curve[i]["D"],
                    "h": per_curve[i]["h"],
                    "two_divides_h": per_curve[i]["h"] % 2 == 0,
                    "quadratic_witness_count": recs[i]["quadratic_witness_count"],
                    "quadratic_witness_masks": recs[i]["quadratic_witness_masks"],
                    "lambda_min": recs[i]["lambda_min"],
                }
                for i in bip
            ]

    # Genus-theory diagnosis at k = 6:
    bip6 = [r for r in per_curve if r["by_k"]["6"]["bipartite"]]
    genus_diagnosis = {
        "k6_bipartite_count": len(bip6),
        "all_k6_bipartite_have_2_div_h": all(r["h"] % 2 == 0 for r in bip6),
        "all_k6_bipartite_witnessed_by_single_quadratic_char": all(
            r["by_k"]["6"]["quadratic_witness_count"] == 1 for r in bip6
        ),
        "k6_spectral_matches_structural": all(
            r["by_k"]["6"]["spectral_bipartite"] == r["by_k"]["6"]["bipartite"]
            for r in per_curve
        ),
    }

    # Pre-registered thresholds.
    checks = {
        "bipartite_0_of_40_at_k10": summary["10"]["bipartite_count"] == 0,
        "bipartite_0_of_40_at_k14": summary["14"]["bipartite_count"] == 0,
        "median_rho2_k10_le_0.58": summary["10"]["median_rho2"] <= 0.58,
        "median_rho2_k14_le_0.50": summary["14"]["median_rho2"] <= 0.50,
        "median_ratio_in_band_all_k": all(
            summary[str(k)]["median_ratio"] >= 0.95 and
            summary[str(k)]["median_ratio"] <= 1.35
            for k in KS
        ),
        "genus_character_diagnosis_k6": (
            genus_diagnosis["all_k6_bipartite_have_2_div_h"] and
            genus_diagnosis["all_k6_bipartite_witnessed_by_single_quadratic_char"]
        ),
    }
    supported = all(checks.values())
    verdict = "supports" if supported else "refutes"

    result = {
        "ok": True,
        "curves": len(curves),
        "seed": SEED,
        "p_range": [P_LO, P_HI],
        "p_generation_window": [P_GEN_LO, P_GEN_HI],
        "h_range": [min(c["h"] for c in curves), max(c["h"] for c in curves)],
        "curves_generated_tested": tried,
        "curves_point_counted": counted,
        "primes_tried": primes_tried,
        "summary": summary,
        "genus_diagnosis": genus_diagnosis,
        "threshold_checks": checks,
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
        "curve_data": [
            {
                "p": r["p"], "a": r["a"], "b": r["b"], "r": r["r"],
                "t": r["t"], "D": r["D"], "h": r["h"],
                "generator_primes": r["generator_primes"],
                "group_orders": r["group_orders"],
                "by_k": {
                    key: {
                        "connected": r["by_k"][key]["connected"],
                        "rho2": r["by_k"][key]["rho2"],
                        "ratio": r["by_k"][key]["ratio"],
                        "lambda_min": r["by_k"][key]["lambda_min"],
                        "bipartite": r["by_k"][key]["bipartite"],
                        "quadratic_witness_count": r["by_k"][key]["quadratic_witness_count"],
                        "mixing_time": r["by_k"][key]["mixing_time"],
                    }
                    for key in r["by_k"]
                },
            }
            for r in per_curve
        ],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    print("T-7386 done in %.2fs (gen %.2fs); verdict=%s" % (
        time.time() - t0, gen_time, verdict), file=sys.stderr)


if __name__ == "__main__":
    main()
