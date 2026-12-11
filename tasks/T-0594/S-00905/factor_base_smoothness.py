#!/usr/bin/env python3
"""
T-0594: Empirical benchmark of prime-field factor-base smoothness density for
m = 2 and m = 3 point decompositions across 6 certified prime-order elliptic curves
spanning 16 to 28 bits (including desk instance I-001 at 24 bits).

Compares size-matched negation-closed factor bases (F = 2K ~ p^(1/m)) from:
  (a) interval      : x-coordinate interval [0, B] with B ~ p^(1/m)
  (b1) rat_mobius   : degree-1 rational map (Mobius transformation) x(t) = (3t + 7)/(5t + 11)
  (b2) rat_quad     : degree-2 rational map x(t) = (t^2 + 2)/(t^2 + 3t + 5)
  (b3) rat_cubic    : degree-3 rational map x(t) = (t^3 + 2t + 1)/(t^2 + 5t + 7)
  (c) random_subset : uniformly random abscissa subset of identical cardinality F = 2K
  (d) ap_control    : additive-structure control {+-[j]P : 1 <= j <= K} (subgroup AP)

For every (curve, m, family), measures:
  - exact empirical hit count and hit probability p_hat (non-degenerate decompositions),
  - exact empirical mean unordered multiplicity vs exact combinatorial lambda = M_m(F)/(r-1) (~ 1/m!),
  - exact Poisson random-subset expectation p_poisson = 1 - exp(-lambda),
  - 95% Wilson score confidence interval and two-sided z-score against p_poisson,
  - exact 2-sumset support |F+F| and additive energy E(F) (for m = 3 on all curves).

Pure Python 3 standard library only (deterministic, fixed seed).
"""

import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Basic arithmetic & curve primitives
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(n: int, p: int):
    """Tonelli-Shanks square root mod odd prime p, or None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 0, t
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n: int, P, a: int, p: int):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def certify_prime_order_curve(name: str, p: int, a: int, b: int, r: int, P):
    """Unconditionally certify #E(F_p) = r (prime) via Hasse's theorem:
    if r is prime, |p + 1 - r| <= 2*sqrt(p), p > 37, and P != O satisfies [r]P = O,
    then no other multiple k*r (k >= 2) lies in the Hasse interval, proving #E(F_p) = r.
    """
    assert p > 37 and is_prime(p), f"{name}: p not prime"
    assert is_prime(r), f"{name}: r not prime"
    assert r != p, f"{name}: anomalous curve excluded"
    assert (4 * a**3 + 27 * b**2) % p != 0, f"{name}: singular"
    x, y = P
    assert (y * y - (x * x * x + a * x + b)) % p == 0, f"{name}: P not on curve"
    assert abs(p + 1 - r) <= 2 * math.isqrt(p), f"{name}: r outside Hasse bound"
    assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2, f"{name}: 2r overlaps Hasse bound"
    assert ec_mul(r, P, a, p) is None, f"{name}: [r]P != O"


# ---------------------------------------------------------------------------
# Six certified prime-order curves spanning 16 to 28 bits (general j != 0, 1728)
# ---------------------------------------------------------------------------

CURVES = [
    # (name, bits, p, a, b, r, P)
    ("C16",   16, 49157,     3,        7,        49463,     (1, 1552)),
    ("C18",   18, 196613,    3,        10,       195929,    (2, 69655)),
    ("C20",   20, 786433,    3,        28,       785333,    (1, 160689)),
    ("C22",   22, 3145739,   3,        55,       3143299,   (5, 3085488)),
    ("I-001", 24, 16417519,  10228913, 11336049, 16411033,  (652033, 2706993)),
    ("C28",   28, 201326611, 3,        43,       201301519, (1, 58929334)),
]


# ---------------------------------------------------------------------------
# Size-matched negation-closed factor base builders (exact cardinality F = 2K)
# ---------------------------------------------------------------------------

def build_factor_base(family: str, K: int, p: int, a: int, b: int, P_gen, rng: random.Random):
    """Return (xs, ys, meta) with len(xs) == K distinct valid abscissae on E(F_p),
    each representing the opposite pair {(x, y), (x, p - y)} so |F| = 2K."""
    xs = []
    ys = []
    seen = set()

    def try_add(x: int) -> bool:
        x %= p
        if x in seen:
            return False
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            # Canonicalize y = min(y, p - y)
            if y > p - y:
                y = p - y
            seen.add(x)
            xs.append(x)
            ys.append(y)
            return True
        return False

    meta = {}
    if family == "interval":
        x = 0
        while len(xs) < K:
            try_add(x)
            x += 1
        meta["B_max"] = x - 1
    elif family == "rat_mobius":
        # Degree-1 rational map: x(t) = (3t + 7) / (5t + 11) mod p
        t = 1
        while len(xs) < K:
            den = (5 * t + 11) % p
            if den != 0:
                x = ((3 * t + 7) * pow(den, -1, p)) % p
                try_add(x)
            t += 1
        meta["t_max"] = t - 1
    elif family == "rat_quad":
        # Degree-2 rational map: x(t) = (t^2 + 2) / (t^2 + 3t + 5) mod p
        t = 1
        while len(xs) < K:
            den = (t * t + 3 * t + 5) % p
            if den != 0:
                x = ((t * t + 2) * pow(den, -1, p)) % p
                try_add(x)
            t += 1
        meta["t_max"] = t - 1
    elif family == "rat_cubic":
        # Degree-3 rational map: x(t) = (t^3 + 2t + 1) / (t^2 + 5t + 7) mod p
        t = 1
        while len(xs) < K:
            den = (t * t + 5 * t + 7) % p
            if den != 0:
                x = ((t * t * t + 2 * t + 1) * pow(den, -1, p)) % p
                try_add(x)
            t += 1
        meta["t_max"] = t - 1
    elif family == "random_subset":
        while len(xs) < K:
            try_add(rng.randrange(p))
    elif family == "ap_control":
        # Additive-structure control: {+-[j]P : 1 <= j <= K}
        cur = P_gen
        for _ in range(K):
            x, y = cur
            if y > p - y:
                y = p - y
            assert x not in seen
            seen.add(x)
            xs.append(x)
            ys.append(y)
            cur = ec_add(cur, P_gen, a, p)
    else:
        raise ValueError(f"Unknown family: {family}")

    assert len(xs) == K
    return xs, ys, meta


def sample_random_targets(T: int, p: int, a: int, b: int, rng: random.Random):
    """Sample T independent uniformly random points R in E(F_p)\\{O}.
    Since r is odd, every valid affine x has exactly two opposite points (x, +-y),
    so choosing uniform x until valid and uniform sign bit gives the EXACT uniform
    distribution over E(F_p)\\{O}.
    """
    targets = []
    while len(targets) < T:
        x = rng.randrange(p)
        y = sqrt_mod((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            if rng.getrandbits(1):
                y = p - y
            targets.append((x, y))
    return targets


# ---------------------------------------------------------------------------
# Statistics helpers: Wilson 95% CI and two-sided z-score
# ---------------------------------------------------------------------------

def wilson_ci95(hits: int, n: int):
    """Exact 95% Wilson score confidence interval for binomial proportion."""
    z = 1.959963984540054
    p_hat = hits / n
    denom = 1.0 + z * z / n
    center = (p_hat + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p_hat * (1.0 - p_hat) + z * z / (4.0 * n)) / n)) / denom
    return max(0.0, center - half), min(1.0, center + half)


def z_score_binom(hits: int, n: int, p0: float) -> float:
    se = math.sqrt(p0 * (1.0 - p0) / n)
    if se == 0.0:
        return 0.0
    return (hits / n - p0) / se


# ---------------------------------------------------------------------------
# Exact m = 2 decomposition evaluator (Montgomery batch inversion)
# ---------------------------------------------------------------------------

def eval_m2(xs, ys, targets, p: int, a: int, r: int):
    """Measure exact non-degenerate m = 2 decompositions R = P_1 + P_2 (P_1, P_2 in F)
    across targets using Montgomery batch inversion.
    Returns (hits, total_unordered_mult, verified_witnesses)."""
    K = len(xs)
    F = 2 * K
    x_to_y = {xs[i]: ys[i] for i in range(K)}
    x_set = set(xs)
    hits = 0
    total_mult = 0
    verified = 0

    prods = [0] * K
    dxs = [0] * K

    for rx, ry in targets:
        acc = 1
        same_x_idx = -1
        for i in range(K):
            d = rx - xs[i]
            if d == 0:
                same_x_idx = i
                d = 1
            elif d < 0:
                d += p
            dxs[i] = d
            acc = (acc * d) % p
            prods[i] = acc
        inv_acc = pow(acc, -1, p)

        ord_hits = 0
        diag_hits = 0
        witness = None

        for i in range(K - 1, -1, -1):
            prev = prods[i - 1] if i > 0 else 1
            inv_d = (inv_acc * prev) % p
            inv_acc = (inv_acc * dxs[i]) % p
            if i == same_x_idx:
                continue
            xi = xs[i]
            yi = ys[i]
            # P1 = (xi, -yi) -> R - P1 = R + (xi, yi), slope = (ry - yi)/(rx - xi)
            lam1 = ((ry - yi) * inv_d) % p
            x3_1 = (lam1 * lam1 - rx - xi) % p
            if x3_1 in x_set:
                ord_hits += 1
                y3_1 = (lam1 * (rx - x3_1) - ry) % p
                if x3_1 == xi and y3_1 == (p - yi):
                    diag_hits += 1
                if witness is None:
                    witness = ((xi, p - yi), (x3_1, y3_1))
            # P1 = (xi, +yi) -> R - P1 = R + (xi, -yi), slope = (ry + yi)/(rx - xi)
            lam2 = ((ry + yi) * inv_d) % p
            x3_2 = (lam2 * lam2 - rx - xi) % p
            if x3_2 in x_set:
                ord_hits += 1
                y3_2 = (lam2 * (rx - x3_2) - ry) % p
                if x3_2 == xi and y3_2 == yi:
                    diag_hits += 1
                if witness is None:
                    witness = ((xi, yi), (x3_2, y3_2))

        # Handle edge case rx == xs[i]: R = +-P_i -> R - (-R) = 2R
        if same_x_idx != -1:
            # P1 = -R = (rx, p - ry) is in F; R - P1 = 2R
            lam_d = ((3 * rx * rx + a) * pow(2 * ry, -1, p)) % p
            x2r = (lam_d * lam_d - 2 * rx) % p
            if x2r in x_set:
                ord_hits += 1
                y2r = (lam_d * (rx - x2r) - ry) % p
                if x2r == rx and y2r == (p - ry):
                    diag_hits += 1
                if witness is None:
                    witness = ((rx, p - ry), (x2r, y2r))

        assert (ord_hits + diag_hits) % 2 == 0
        mult = (ord_hits + diag_hits) // 2
        if mult > 0:
            hits += 1
            total_mult += mult
            if verified < 5:
                assert ec_add(witness[0], witness[1], a, p) == (rx, ry)
                assert witness[0][0] in x_to_y and witness[1][0] in x_to_y
                verified += 1

    return hits, total_mult, verified


# ---------------------------------------------------------------------------
# Exact m = 3 decomposition evaluator (full pair-sum table + batch lookup)
# ---------------------------------------------------------------------------

def build_pair_sum_table(xs, ys, p: int, a: int):
    """Build exact hash table of all non-zero unordered 2-sums P_i + P_j (P_i, P_j in F).
    Point index 2*i = (xs[i], +ys[i]), 2*i+1 = (xs[i], -ys[i]), negation = idx ^ 1.
    Returns (pair_table, unique_2sums, ordered_energy_E).
    """
    K = len(xs)
    F = 2 * K
    pts = []
    for i in range(K):
        pts.append((xs[i], ys[i]))
        pts.append((xs[i], p - ys[i]))

    # Store dict: S -> list of (idx1, idx2) unordered non-canceling pairs (idx1 <= idx2, idx1 != idx2 ^ 1)
    pair_table = {}

    # 1. Diagonal doublings: 2 * P_idx for idx = 0..F-1
    # Batch invert 2*ys[i] for i = 0..K-1
    prods = [0] * K
    acc = 1
    for i in range(K):
        d = (2 * ys[i]) % p
        acc = (acc * d) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    for i in range(K - 1, -1, -1):
        prev = prods[i - 1] if i > 0 else 1
        inv_2y = (inv_acc * prev) % p
        inv_acc = (inv_acc * ((2 * ys[i]) % p)) % p
        xi, yi = xs[i], ys[i]
        num = (3 * xi * xi + a) % p
        lam = (num * inv_2y) % p
        x3 = (lam * lam - 2 * xi) % p
        y3 = (lam * (xi - x3) - yi) % p
        S_pos = (x3, y3)
        S_neg = (x3, p - y3)
        pair_table.setdefault(S_pos, []).append((2 * i, 2 * i))
        pair_table.setdefault(S_neg, []).append((2 * i + 1, 2 * i + 1))

    # 2. Off-diagonal pairs with distinct abscissae i < j (4 sign combos per (i, j), sharing dx = xs[j] - xs[i])
    for i in range(K - 1):
        xi, yi = xs[i], ys[i]
        m_len = K - 1 - i
        dxs = [0] * m_len
        pr = [0] * m_len
        acc = 1
        for off in range(m_len):
            d = xs[i + 1 + off] - xi
            if d < 0:
                d += p
            dxs[off] = d
            acc = (acc * d) % p
            pr[off] = acc
        inv_acc = pow(acc, -1, p)
        i_pos = 2 * i
        i_neg = 2 * i + 1
        for off in range(m_len - 1, -1, -1):
            prev = pr[off - 1] if off > 0 else 1
            inv_d = (inv_acc * prev) % p
            inv_acc = (inv_acc * dxs[off]) % p
            j = i + 1 + off
            xj, yj = xs[j], ys[j]
            j_pos = 2 * j
            j_neg = 2 * j + 1
            # (+, +) and (-, -) are negations of each other!
            lam_pp = ((yj - yi) * inv_d) % p
            x_pp = (lam_pp * lam_pp - xi - xj) % p
            y_pp = (lam_pp * (xi - x_pp) - yi) % p
            pair_table.setdefault((x_pp, y_pp), []).append((i_pos, j_pos))
            pair_table.setdefault((x_pp, p - y_pp), []).append((i_neg, j_neg))
            # (+, -) and (-, +) are negations of each other!
            lam_pm = ((-yj - yi) * inv_d) % p
            x_pm = (lam_pm * lam_pm - xi - xj) % p
            y_pm = (lam_pm * (xi - x_pm) - yi) % p
            pair_table.setdefault((x_pm, y_pm), []).append((i_pos, j_neg))
            pair_table.setdefault((x_pm, p - y_pm), []).append((i_neg, j_pos))

    # Compute exact ordered additive energy E(F) = sum_S r_ord(S)^2
    # Zero sum O has ordered multiplicity F (from (idx, idx^1));
    # Each non-zero unordered pair (a, b) contributes 1 to r_ord if a == b else 2.
    energy = F * F
    for plist in pair_table.values():
        r_ord = 0
        for a_idx, b_idx in plist:
            r_ord += 1 if a_idx == b_idx else 2
        energy += r_ord * r_ord

    return pair_table, pts, len(pair_table), energy


def eval_m3(xs, ys, targets, p: int, a: int):
    """Measure exact non-degenerate m = 3 decompositions R = P_1 + P_2 + P_3 (no P_u + P_v = O)
    across targets using the exact pair-sum table + Montgomery batch inversion."""
    K = len(xs)
    pair_table, pts, unique_2sums, energy = build_pair_sum_table(xs, ys, p, a)
    hits = 0
    total_mult = 0
    verified = 0

    prods = [0] * K
    dxs = [0] * K

    for rx, ry in targets:
        acc = 1
        same_x_idx = -1
        for i in range(K):
            d = rx - xs[i]
            if d == 0:
                same_x_idx = i
                d = 1
            elif d < 0:
                d += p
            dxs[i] = d
            acc = (acc * d) % p
            prods[i] = acc
        inv_acc = pow(acc, -1, p)

        triples = set()
        for i in range(K - 1, -1, -1):
            prev = prods[i - 1] if i > 0 else 1
            inv_d = (inv_acc * prev) % p
            inv_acc = (inv_acc * dxs[i]) % p
            if i == same_x_idx:
                continue
            xi, yi = xs[i], ys[i]

            # P3 = (xi, -yi) [idx = 2*i+1] => S = R - P3 = R + (xi, yi)
            lam1 = ((ry - yi) * inv_d) % p
            sx1 = (lam1 * lam1 - rx - xi) % p
            sy1 = (lam1 * (rx - sx1) - ry) % p
            plist1 = pair_table.get((sx1, sy1))
            if plist1 is not None:
                c_idx = 2 * i + 1
                neg_c = 2 * i
                for a_idx, b_idx in plist1:
                    if a_idx != neg_c and b_idx != neg_c:
                        if c_idx <= a_idx:
                            triples.add((c_idx, a_idx, b_idx))
                        elif c_idx <= b_idx:
                            triples.add((a_idx, c_idx, b_idx))
                        else:
                            triples.add((a_idx, b_idx, c_idx))

            # P3 = (xi, +yi) [idx = 2*i] => S = R - P3 = R + (xi, -yi)
            lam2 = ((ry + yi) * inv_d) % p
            sx2 = (lam2 * lam2 - rx - xi) % p
            sy2 = (lam2 * (rx - sx2) - ry) % p
            plist2 = pair_table.get((sx2, sy2))
            if plist2 is not None:
                c_idx = 2 * i
                neg_c = 2 * i + 1
                for a_idx, b_idx in plist2:
                    if a_idx != neg_c and b_idx != neg_c:
                        if c_idx <= a_idx:
                            triples.add((c_idx, a_idx, b_idx))
                        elif c_idx <= b_idx:
                            triples.add((a_idx, c_idx, b_idx))
                        else:
                            triples.add((a_idx, b_idx, c_idx))

        # Edge case rx == xs[i]: P3 = -R => S = R - (-R) = 2R
        if same_x_idx != -1:
            lam_d = ((3 * rx * rx + a) * pow(2 * ry, -1, p)) % p
            sx = (lam_d * lam_d - 2 * rx) % p
            sy = (lam_d * (rx - sx) - ry) % p
            plist = pair_table.get((sx, sy))
            if plist is not None:
                # Which index is -R = (rx, p - ry)?
                c_idx = 2 * same_x_idx if (p - ry) == ys[same_x_idx] else 2 * same_x_idx + 1
                neg_c = c_idx ^ 1
                for a_idx, b_idx in plist:
                    if a_idx != neg_c and b_idx != neg_c:
                        triples.add(tuple(sorted((a_idx, b_idx, c_idx))))

        if triples:
            hits += 1
            total_mult += len(triples)
            if verified < 5:
                a_i, b_i, c_i = next(iter(triples))
                assert a_i != (b_i ^ 1) and a_i != (c_i ^ 1) and b_i != (c_i ^ 1)
                chk = ec_add(ec_add(pts[a_i], pts[b_i], a, p), pts[c_i], a, p)
                assert chk == (rx, ry)
                verified += 1

    return hits, total_mult, verified, unique_2sums, energy


# ---------------------------------------------------------------------------
# Main benchmark runner
# ---------------------------------------------------------------------------

def verify_exact_on_c16(rng: random.Random) -> dict:
    """Exhaustively cross-check eval_m2 and eval_m3 against brute-force tuple
    enumeration on C16 (p=49157, r=49463) for both interval and rat_mobius."""
    _name, _bits, p, a, b, r, P_gen = CURVES[0]
    targets = sample_random_targets(250, p, a, b, rng)
    checks_passed = 0

    # m = 2 exact check (K=111, F=222 -> 24,642 pairs)
    xs2, ys2, _ = build_factor_base("interval", 111, p, a, b, P_gen, rng)
    pts2 = []
    for i in range(111):
        pts2.append((xs2[i], ys2[i]))
        pts2.append((xs2[i], p - ys2[i]))
    exact2 = {}
    for i in range(222):
        for j in range(i, 222):
            if j == (i ^ 1):
                continue
            S = ec_add(pts2[i], pts2[j], a, p)
            if S is not None:
                exact2[S] = exact2.get(S, 0) + 1
    h2, m2, _ = eval_m2(xs2, ys2, targets, p, a, r)
    assert h2 == sum(1 for t in targets if t in exact2)
    assert m2 == sum(exact2.get(t, 0) for t in targets)
    checks_passed += 1

    # m = 3 exact check (K=18, F=36 -> 7,788 non-degenerate triples)
    exact3_densities = {}
    for fam in ("interval", "rat_mobius", "rat_quad", "rat_cubic"):
        xs3, ys3, _ = build_factor_base(fam, 18, p, a, b, P_gen, rng)
        pts3 = []
        for i in range(18):
            pts3.append((xs3[i], ys3[i]))
            pts3.append((xs3[i], p - ys3[i]))
        exact3 = {}
        for i in range(36):
            for j in range(i, 36):
                if j == (i ^ 1):
                    continue
                S2 = ec_add(pts3[i], pts3[j], a, p)
                for k in range(j, 36):
                    if k == (i ^ 1) or k == (j ^ 1):
                        continue
                    S3 = ec_add(S2, pts3[k], a, p)
                    if S3 is not None:
                        exact3[S3] = exact3.get(S3, 0) + 1
        h3, m3, _, _, _ = eval_m3(xs3, ys3, targets, p, a)
        assert h3 == sum(1 for t in targets if t in exact3)
        assert m3 == sum(exact3.get(t, 0) for t in targets)
        exact3_densities[fam] = round(len(exact3) / (r - 1), 5)
        checks_passed += 1

    return {
        "checks_passed": checks_passed,
        "c16_m2_interval_exact_density": round(len(exact2) / (r - 1), 5),
        "c16_m3_exact_densities": exact3_densities,
    }


def main():
    t0 = time.time()
    rng = random.Random(20261211)

    # 1. Certify all 6 prime-order curves via Hasse's theorem
    for name, _bits, p, a, b, r, P_gen in CURVES:
        certify_prime_order_curve(name, p, a, b, r, P_gen)

    # 2. Exhaustive cross-check of eval_m2 and eval_m3 on C16
    c16_exact = verify_exact_on_c16(random.Random(12345))

    families_main = ["interval", "rat_mobius", "rat_quad", "rat_cubic", "random_subset"]
    families_all = families_main + ["ap_control"]

    # Sample sizes per curve chosen for razor-sharp CIs and fast reproducible runtime (< 15s)
    T_m2_by_bits = {16: 1000, 18: 1000, 20: 1000, 22: 800, 24: 500, 28: 300}
    T_m3_by_bits = {16: 1000, 18: 1000, 20: 1000, 22: 1000, 24: 1000, 28: 1000}

    rows_m2 = []
    rows_m3 = []

    print("=== T-0594: Prime-Field Factor-Base Smoothness Density Benchmark (16b - 28b) ===")
    print(f"Certified {len(CURVES)} prime-order curves via Hasse-interval theorem.")
    print(f"Exhaustive C16 cross-check: {c16_exact}")
    print()

    # --- m = 2 benchmark ---
    print("--- m = 2 (F = 2K ~ p^(1/2), lambda = F^2/(2(r-1)) ~ 1/2, Poisson baseline 1 - e^-lambda ~ 0.3935) ---")
    hdr2 = (
        f"{'Curve':6s} {'Bits':>4s} {'F':>6s} {'T':>5s} {'Family':14s} "
        f"{'Hits':>5s} {'p_hat':>7s} {'95% CI':>17s} {'p_Pois':>7s} {'z':>7s} "
        f"{'mu_emp':>7s} {'lam':>7s}"
    )
    print(hdr2)
    print("-" * len(hdr2))

    for name, bits, p, a, b, r, P_gen in CURVES:
        K = max(10, round(p ** 0.5) // 2)
        F = 2 * K
        T = T_m2_by_bits[bits]
        targets = sample_random_targets(T, p, a, b, rng)
        lam = (F * F / 2.0) / (r - 1)
        p_pois = 1.0 - math.exp(-lam)

        # Run ap_control on C16..C22 (and C24/C28 too? fast for ap_control on C16..C24, skip on C28 or include!)
        fams = families_all if bits <= 24 else families_main
        for fam in fams:
            xs, ys, meta = build_factor_base(fam, K, p, a, b, P_gen, rng)
            hits, total_mult, ver = eval_m2(xs, ys, targets, p, a, r)
            p_hat = hits / T
            ci_lo, ci_hi = wilson_ci95(hits, T)
            z = z_score_binom(hits, T, p_pois)
            mu_emp = total_mult / T
            rows_m2.append({
                "curve": name, "bits": bits, "p": p, "r": r, "F": F, "K": K, "T": T,
                "family": fam, "hits": hits, "p_hat": p_hat, "ci_lo": ci_lo, "ci_hi": ci_hi,
                "lam": lam, "p_pois": p_pois, "z": z, "mu_emp": mu_emp, "meta": meta,
            })
            print(
                f"{name:6s} {bits:4d} {F:6d} {T:5d} {fam:14s} "
                f"{hits:5d} {p_hat:7.4f} [{ci_lo:6.4f}, {ci_hi:6.4f}] {p_pois:7.4f} {z:+7.2f} "
                f"{mu_emp:7.4f} {lam:7.4f}"
            )

    print()
    # --- m = 3 benchmark ---
    print("--- m = 3 (F = 2K ~ p^(1/3), lambda = F(F^2+2)/(6(r-1)) ~ 1/6, Poisson baseline 1 - e^-lambda ~ 0.1535) ---")
    hdr3 = (
        f"{'Curve':6s} {'Bits':>4s} {'F':>5s} {'T':>5s} {'Family':14s} "
        f"{'Hits':>5s} {'p_hat':>7s} {'95% CI':>17s} {'p_Pois':>7s} {'z':>7s} "
        f"{'mu_emp':>7s} {'lam':>7s} {'E/E_min':>8s}"
    )
    print(hdr3)
    print("-" * len(hdr3))

    for name, bits, p, a, b, r, P_gen in CURVES:
        K = max(10, round(p ** (1.0 / 3.0)) // 2)
        F = 2 * K
        T = T_m3_by_bits[bits]
        targets = sample_random_targets(T, p, a, b, rng)
        # Exact non-degenerate unordered 3-multisets: F*(F^2 + 2)/6
        M3 = F * (F * F + 2) // 6
        lam = M3 / (r - 1)
        p_pois = 1.0 - math.exp(-lam)
        # Minimum possible ordered additive energy for a negation-closed Sidon-like set of size F:
        # O has mult F (F^2), F diagonal doubles (F*1^2), F*(F-2)/2 off-diagonal pairs each mult 2 (2*F*(F-2))
        E_min = 3 * F * F - 3 * F

        for fam in families_all:
            xs, ys, meta = build_factor_base(fam, K, p, a, b, P_gen, rng)
            hits, total_mult, ver, uniq2, energy = eval_m3(xs, ys, targets, p, a)
            p_hat = hits / T
            ci_lo, ci_hi = wilson_ci95(hits, T)
            z = z_score_binom(hits, T, p_pois)
            mu_emp = total_mult / T
            e_ratio = energy / E_min
            rows_m3.append({
                "curve": name, "bits": bits, "p": p, "r": r, "F": F, "K": K, "T": T,
                "family": fam, "hits": hits, "p_hat": p_hat, "ci_lo": ci_lo, "ci_hi": ci_hi,
                "lam": lam, "p_pois": p_pois, "z": z, "mu_emp": mu_emp,
                "unique_2sums": uniq2, "energy": energy, "e_ratio": e_ratio, "meta": meta,
            })
            print(
                f"{name:6s} {bits:4d} {F:5d} {T:5d} {fam:14s} "
                f"{hits:5d} {p_hat:7.4f} [{ci_lo:6.4f}, {ci_hi:6.4f}] {p_pois:7.4f} {z:+7.2f} "
                f"{mu_emp:7.4f} {lam:7.4f} {e_ratio:8.4f}"
            )

    # Pooled summary across all 6 curves per family for m = 2 and m = 3
    print()
    print("=== Pooled Summary Across All 6 Curves (16b - 28b) ===")
    pooled_m2 = {}
    pooled_m3 = {}
    for label, rows, out_dict in [("m=2", rows_m2, pooled_m2), ("m=3", rows_m3, pooled_m3)]:
        print(f"  [{label}]")
        for fam in families_all:
            sub = [row for row in rows if row["family"] == fam]
            tot_T = sum(row["T"] for row in sub)
            tot_hits = sum(row["hits"] for row in sub)
            exp_hits = sum(row["T"] * row["p_pois"] for row in sub)
            p_hat = tot_hits / tot_T
            p_exp = exp_hits / tot_T
            ci_lo, ci_hi = wilson_ci95(tot_hits, tot_T)
            # Exact Poisson-binomial variance for pooled z-score
            var_sum = sum(row["T"] * row["p_pois"] * (1.0 - row["p_pois"]) for row in sub)
            z_pool = (tot_hits - exp_hits) / math.sqrt(var_sum)
            ratio = p_hat / p_exp
            out_dict[fam] = {
                "hits": tot_hits,
                "trials": tot_T,
                "p_hat": round(p_hat, 5),
                "p_pois": round(p_exp, 5),
                "ratio": round(ratio, 4),
                "z_pooled": round(z_pool, 2),
                "ci95": [round(ci_lo, 5), round(ci_hi, 5)],
            }
            print(
                f"    {fam:14s}: {tot_hits:4d}/{tot_T:<4d} = {p_hat:.4f} "
                f"(95% CI [{ci_lo:.4f}, {ci_hi:.4f}]) vs Poisson {p_exp:.4f} | "
                f"ratio={ratio:.4f}, z={z_pool:+.2f}"
            )

    elapsed_s = round(time.time() - t0, 3)
    print(f"\nElapsed: {elapsed_s}s")

    # Determine whether ANY algebraic family significantly beats uniform random-subset rate (z > +3.0)
    alg_fams = ["interval", "rat_mobius", "rat_quad", "rat_cubic"]
    max_alg_z_m2 = max(pooled_m2[f]["z_pooled"] for f in alg_fams)
    max_alg_z_m3 = max(pooled_m3[f]["z_pooled"] for f in alg_fams)
    any_alg_beats_random = (max_alg_z_m2 > 3.0) or (max_alg_z_m3 > 3.0)
    ap_control_detected = (pooled_m2["ap_control"]["z_pooled"] < -20.0) and (pooled_m3["ap_control"]["z_pooled"] < -20.0)

    result_json = {
        "ok": True,
        "c16_exact_cross_checks_passed": c16_exact["checks_passed"],
        "c16_m2_interval_exact_density": c16_exact["c16_m2_interval_exact_density"],
        "curves_certified": len(CURVES),
        "bit_sizes": [c[1] for c in CURVES],
        "includes_I001": True,
        "families_tested": families_all,
        "m2_pooled_interval_hits": pooled_m2["interval"]["hits"],
        "m2_pooled_rat_mobius_hits": pooled_m2["rat_mobius"]["hits"],
        "m2_pooled_rat_quad_hits": pooled_m2["rat_quad"]["hits"],
        "m2_pooled_rat_cubic_hits": pooled_m2["rat_cubic"]["hits"],
        "m2_pooled_random_hits": pooled_m2["random_subset"]["hits"],
        "m2_pooled_ap_hits": pooled_m2["ap_control"]["hits"],
        "m2_pooled_trials": pooled_m2["interval"]["trials"],
        "m3_pooled_interval_hits": pooled_m3["interval"]["hits"],
        "m3_pooled_rat_mobius_hits": pooled_m3["rat_mobius"]["hits"],
        "m3_pooled_rat_quad_hits": pooled_m3["rat_quad"]["hits"],
        "m3_pooled_rat_cubic_hits": pooled_m3["rat_cubic"]["hits"],
        "m3_pooled_random_hits": pooled_m3["random_subset"]["hits"],
        "m3_pooled_ap_hits": pooled_m3["ap_control"]["hits"],
        "m3_pooled_trials": pooled_m3["interval"]["trials"],
        "max_algebraic_z_m2": max_alg_z_m2,
        "max_algebraic_z_m3": max_alg_z_m3,
        "any_algebraic_family_beats_random_3sigma": any_alg_beats_random,
        "ap_control_collapse_detected": ap_control_detected,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result_json, sort_keys=True))


if __name__ == "__main__":
    main()
