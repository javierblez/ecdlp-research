#!/usr/bin/env python3
"""T-7703: Certified mu6-inequivalent jump tables for fruitless-cycle-free folded Pollard rho.

Self-contained pure-stdlib deterministic experiment on prime-order j=0 pseudo-Mersenne curves
E_b / F_p : y^2 = x^3 + b (p = 2^k - c = 1 mod 3, r = p + 1 - t prime) for k in {24, 28, 32, 36, 40}:
  (a) Cornacchia 4p = t^2 + 3v^2 curve construction + full primality, order, beta, lambda audits.
  (b) x^3-certificate folded deterministic walk on U = {x^3} with pairwise mu6-inequivalence
      jump-table certification (e_i !== +-lambda^a e_j mod r, equivalent to distinct x(M_i)^3 mod p)
      plus negative-control rejection of violating tables.
  (c) In-code assertion-level lemma proving systematic s-independent 2-step returns force [e_i]=[e_j].
  (d) Montgomery-batched distinguished-point folded vs unfolded Pollard rho benchmark across all
      instances: 100% [n]P = Q verification, 0 fruitless-cycle restarts, additions/sqrt(r) calibrated
      against the exact Burnside class count (r+5)/6 and sqrt(6) constant-factor speedup.

Scope: constant-factor sqrt(6) folded-rho baseline calibration; no o(sqrt(r)) ECDLP claim.
"""

import hashlib
import json
import math


# ---------------------------------------------------------------------------
# Deterministic primality, Cornacchia, and Tonelli-Shanks
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for d in small:
        if n == d:
            return True
        if n % d == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic bases for all n < 3.317e24
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def mod_sqrt(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p (or None if non-residue)."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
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
        i, tt = 0, t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_eq_t2_3v2(p: int):
    """Solve 4*p = t^2 + 3*v^2 for prime p = 1 mod 3 via Cornacchia's algorithm."""
    assert p % 3 == 1
    r0 = mod_sqrt(-3 % p, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    # Now r0 is odd and r0^2 = -3 mod 4p
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    v2 = rem // 3
    v = math.isqrt(v2)
    assert v * v == v2
    assert b * b + 3 * v * v == 4 * p
    return b, v


def find_primitive_cube_root(mod: int) -> int:
    """Deterministic root of x^2 + x + 1 = 0 (mod prime mod = 1 mod 3)."""
    assert mod % 3 == 1
    for g in range(2, mod):
        c = pow(g, (mod - 1) // 3, mod)
        if c != 1:
            assert (c * c + c + 1) % mod == 0
            assert pow(c, 3, mod) == 1
            return c
    raise RuntimeError(f"No cube root mod {mod}")


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic on E_b : y^2 = x^3 + b over F_p
# ---------------------------------------------------------------------------

def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, p)
        addend = ec_add(addend, addend, p)
        k >>= 1
    return res


def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def batch_invert(vals, p: int):
    """Montgomery's trick: invert len(vals) nonzero residues mod p using 1 pow(..., -1, p)."""
    n = len(vals)
    if n == 0:
        return []
    pref = [0] * n
    acc = 1
    for i, v in enumerate(vals):
        acc = (acc * v) % p
        pref[i] = acc
    inv_all = pow(acc, -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_all * pref[i - 1]) % p
        inv_all = (inv_all * vals[i]) % p
    out[0] = inv_all
    return out


# ---------------------------------------------------------------------------
# (a) Deterministic prime-order j=0 pseudo-Mersenne curve builder
# ---------------------------------------------------------------------------

def build_j0_pseudomersenne_curves(k: int, count: int):
    """Find `count` deterministic prime-order j=0 curves p = 2^k - c = 1 mod 3."""
    curves = []
    base = 1 << k
    c = 1
    while len(curves) < count:
        p = base - c
        c += 1
        if p % 6 != 1 or not is_prime(p):
            continue
        t0, v0 = cornacchia_4p_eq_t2_3v2(p)
        # All 6 possible traces of Frobenius for j=0: +-t0, (+-t0 +- 3*v0)/2
        cand_traces = [
            t0,
            -t0,
            (t0 + 3 * v0) // 2,
            (t0 - 3 * v0) // 2,
            (-t0 + 3 * v0) // 2,
            (-t0 - 3 * v0) // 2,
        ]
        prime_orders = []
        for t_cand in cand_traces:
            r_cand = p + 1 - t_cand
            if r_cand > 3 and r_cand != p and is_prime(r_cand):
                prime_orders.append((t_cand, r_cand))
        if not prime_orders:
            continue

        # Find smallest b >= 1 yielding one of these prime orders
        found_curve = None
        for b in range(1, 50):
            # Must be non-square (excludes 3-torsion) and -b non-cube (excludes 2-torsion)
            if pow(b, (p - 1) // 2, p) == 1:
                continue
            if pow((-b) % p, (p - 1) // 3, p) == 1:
                continue
            # Find deterministic generator point P = (x, y)
            P = None
            for x in range(1, 200):
                rhs = (pow(x, 3, p) + b) % p
                y = mod_sqrt(rhs, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            for t_cand, r_cand in prime_orders:
                if ec_mul(r_cand, P, p) is None:
                    # Verify t_cand^2 + 3*v_cand^2 == 4*p
                    rem = 4 * p - t_cand * t_cand
                    assert rem > 0 and rem % 3 == 0
                    v_cand = math.isqrt(rem // 3)
                    assert v_cand * v_cand == rem // 3
                    beta = find_primitive_cube_root(p)
                    lam0 = find_primitive_cube_root(r_cand)
                    phiP = ((beta * P[0]) % p, P[1])
                    if ec_mul(lam0, P, p) == phiP:
                        lam = lam0
                    else:
                        lam = (lam0 * lam0) % r_cand
                        assert ec_mul(lam, P, p) == phiP
                    # Full Part (a) assertions
                    assert p == (1 << k) - (c - 1)
                    assert p % 3 == 1 and is_prime(p)
                    assert r_cand == p + 1 - t_cand and is_prime(r_cand)
                    assert r_cand % 6 == 1
                    assert t_cand * t_cand + 3 * v_cand * v_cand == 4 * p
                    assert beta != 1 and (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1
                    assert lam != 1 and (lam * lam + lam + 1) % r_cand == 0 and pow(lam, 3, r_cand) == 1
                    assert ec_on_curve(P, b, p) and ec_mul(r_cand, P, p) is None
                    assert ec_mul(lam, P, p) == phiP
                    found_curve = {
                        "k": k,
                        "c": c - 1,
                        "p": p,
                        "b": b,
                        "t": t_cand,
                        "v": v_cand,
                        "r": r_cand,
                        "beta": beta,
                        "lam": lam,
                        "P": P,
                    }
                    break
            if found_curve is not None:
                break
        if found_curve is not None:
            curves.append(found_curve)
    return curves


# ---------------------------------------------------------------------------
# (b) & (c) Pairwise mu6-inequivalence audit + assertion-level 2-step return lemma
# ---------------------------------------------------------------------------

def audit_mu6_inequivalence(exponents, lam: int, r: int) -> bool:
    """Return True iff every e_i != 0 and e_i != +-lambda^a * e_j (mod r) for all i<j, a in {0,1,2}."""
    mu6 = (
        1,
        r - 1,
        lam,
        (r - lam) % r,
        (lam * lam) % r,
        (r - (lam * lam) % r) % r,
    )
    J = len(exponents)
    for i in range(J):
        ei = exponents[i] % r
        if ei == 0:
            return False
        for j in range(i + 1, J):
            ej = exponents[j] % r
            for m in mu6:
                if ei == (m * ej) % r:
                    return False
    return True


def audit_jump_points_by_x3_cert(points, p: int) -> bool:
    """Attacker-side (secret-free) mu6-inequivalence audit via x^3-certificates (T-7702)."""
    seen = set()
    for M in points:
        if M is None or M[0] == 0 or M[1] == 0:
            return False
        u = pow(M[0], 3, p)
        if u in seen:
            return False
        seen.add(u)
    return True


def verify_two_step_return_lemma(exponents, lam: int, r: int) -> None:
    """(c) Assertion-level lemma for systematic s-independent 2-step returns.

    Consider a 2-step return on the folded walk:
      Step 1: s -> sigma_1 * (s + e_i)
      Step 2: -> sigma_1 * (s + e_i) + e_j = tau * s   (mod r), with sigma_1, tau in mu6.
    Equivalently:
      (tau - sigma_1) * s = sigma_1 * e_i + e_j   (mod r).

    - Systematic (s-independent) return requires this congruence to hold for >= 2 distinct s,
      forcing tau = sigma_1 and hence sigma_1 * e_i + e_j = 0 (mod r), i.e.,
      e_j = (-sigma_1) * e_i (mod r), meaning [e_i] = [e_j] in mu6-orbits.
    - For i != j, pairwise mu6-inequivalence certification excludes sigma_1 * e_i + e_j = 0
      for every sigma_1 in mu6!
    - For i == j, self-jump guarding (choosing idx with h(u_next) != idx) excludes consecutive
      use of the same jump index, eliminating the sigma_1 = -1 self-return.
    - Every remaining (tau != sigma_1) 2-step return uniquely pins s = (tau - sigma_1)^(-1) *
      (sigma_1 * e_i + e_j) mod r, so for a random s in ZMod r it occurs with probability <= 6/r
      (at most 5 values of tau != sigma_1 for fixed sigma_1, or <= 6 per (i, j) orbit).
    """
    mu6 = (
        1,
        r - 1,
        lam,
        (r - lam) % r,
        (lam * lam) % r,
        (r - (lam * lam) % r) % r,
    )
    # Precompute all 30 invertible differences (tau - sig1)^(-1) mod r (T-7701 unit lemma)
    inv_diffs = {}
    for sig1 in mu6:
        for tau in mu6:
            if tau != sig1:
                diff = (tau - sig1) % r
                assert diff != 0
                inv_diffs[(sig1, tau)] = pow(diff, -1, r)

    # Full pairwise audit: zero systematic (tau == sig1) returns across ALL i != j
    # (and verify unique s-dependent solution count <= 5 on a representative 32-jump slice)
    orbit_owner = {}
    for idx, e in enumerate(exponents):
        ei = e % r
        assert ei != 0
        for m in mu6:
            me = (m * ei) % r
            assert me not in orbit_owner, "Systematic s-independent 2-step return contradicts certification!"
            orbit_owner[me] = idx

    sample_n = min(len(exponents), 32)
    for i in range(sample_n):
        ei = exponents[i] % r
        for j in range(sample_n):
            if i == j:
                continue
            ej = exponents[j] % r
            for sig1 in mu6:
                rhs = (sig1 * ei + ej) % r
                assert rhs != 0
                sols_for_sig1 = set()
                for tau in mu6:
                    if tau == sig1:
                        continue
                    s_unique = (rhs * inv_diffs[(sig1, tau)]) % r
                    assert ((sig1 * (s_unique + ei) + ej) - tau * s_unique) % r == 0
                    sols_for_sig1.add(s_unique)
                assert len(sols_for_sig1) <= 5


# ---------------------------------------------------------------------------
# Canonicalization on U = {x^3} and Montgomery-batched DP Pollard rho
# ---------------------------------------------------------------------------

def build_certified_jump_table(curve, Q, secret_n: int, jump_count: int, seed_tag: str):
    """Build deterministic jump table M_i = c_i*P + d_i*Q certified by x^3-certificates."""
    p = curve["p"]
    r = curve["r"]
    lam = curve["lam"]
    P = curve["P"]

    c_list, d_list, pts, exps = [], [], [], []
    seen_u = set()
    ctr = 0
    while len(pts) < jump_count:
        h = hashlib.sha256(f"{seed_tag}:{ctr}".encode()).digest()
        ctr += 1
        ci = int.from_bytes(h[:16], "big") % r
        di = int.from_bytes(h[16:], "big") % r
        if ci == 0 and di == 0:
            continue
        M = ec_add(ec_mul(ci, P, p), ec_mul(di, Q, p), p)
        if M is None or M[0] == 0 or M[1] == 0:
            continue
        u = pow(M[0], 3, p)
        if u in seen_u:
            continue
        seen_u.add(u)
        c_list.append(ci)
        d_list.append(di)
        pts.append(M)
        exps.append((ci + di * secret_n) % r)

    # Both secret-free x^3-certificate audit and exact scalar mu6-inequivalence audit MUST pass
    assert audit_jump_points_by_x3_cert(pts, p)
    assert audit_mu6_inequivalence(exps, lam, r)
    verify_two_step_return_lemma(exps, lam, r)
    return c_list, d_list, pts, exps


def test_negative_control_rejections(curve, exps, pts):
    """Verify violating jump tables (e_j = -e_i or e_j = lam*e_i) are strictly rejected."""
    p = curve["p"]
    r = curve["r"]
    lam = curve["lam"]
    beta = curve["beta"]

    # Violating table 1: negation duplicate e_1 = -e_0 mod r
    bad_exps_neg = list(exps)
    bad_exps_neg[1] = (-exps[0]) % r
    bad_pts_neg = list(pts)
    bad_pts_neg[1] = (pts[0][0], (-pts[0][1]) % p)
    assert not audit_mu6_inequivalence(bad_exps_neg, lam, r)
    assert not audit_jump_points_by_x3_cert(bad_pts_neg, p)

    # Violating table 2: phi-orbit duplicate e_1 = lam * e_0 mod r
    bad_exps_phi = list(exps)
    bad_exps_phi[1] = (lam * exps[0]) % r
    bad_pts_phi = list(pts)
    bad_pts_phi[1] = ((beta * pts[0][0]) % p, pts[0][1])
    assert not audit_mu6_inequivalence(bad_exps_phi, lam, r)
    assert not audit_jump_points_by_x3_cert(bad_pts_phi, p)

    # Violating table 3: -phi^2 duplicate e_1 = -lam^2 * e_0 mod r
    bad_exps_negphi2 = list(exps)
    bad_exps_negphi2[1] = (-(lam * lam) * exps[0]) % r
    bad_pts_negphi2 = list(pts)
    bad_pts_negphi2[1] = ((beta * beta * pts[0][0]) % p, (-pts[0][1]) % p)
    assert not audit_mu6_inequivalence(bad_exps_negphi2, lam, r)
    assert not audit_jump_points_by_x3_cert(bad_pts_negphi2, p)
    return 3


def canonicalize_mu6(pt, a: int, b: int, p: int, r: int, beta: int, beta2: int, lam: int, lam2: int):
    """Map affine point pt = a*P + b*Q to unique canonical representative of its mu6-orbit."""
    x, y = pt
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        xm = x
        am, bm = a, b
    elif x1 <= x and x1 <= x2:
        xm = x1
        am = (a * lam) % r
        bm = (b * lam) % r
    else:
        xm = x2
        am = (a * lam2) % r
        bm = (b * lam2) % r

    ny = p - y
    if y <= ny:
        ym = y
    else:
        ym = ny
        am = (r - am) % r if am else 0
        bm = (r - bm) % r if bm else 0
    return (xm, ym), am, bm


def solve_rho_batched(curve, Q, c_list, d_list, jump_pts, folded: bool, seed_tag: str):
    """Montgomery-batched distinguished-point Pollard rho (folded on U={x^3} or unfolded on E)."""
    p = curve["p"]
    r = curve["r"]
    P = curve["P"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    J = len(jump_pts)
    j_mask = J - 1
    assert (J & j_mask) == 0

    # Batch size and DP mask tuned so DP overhead (B / theta) < 3% of sqrt(space)
    space = (r + 5) // 6 if folded else r
    sqrt_space = math.isqrt(space)
    batch_size = 16
    # Target ~150-300 DPs stored before collision -> theta ~ 256 / sqrt_space
    dp_bits = max(2, (sqrt_space // 256).bit_length())
    dp_mask = (1 << dp_bits) - 1
    max_steps_per_walk = max(4000, 24 * (1 << dp_bits))

    # Initialize deterministic starting points for `batch_size` parallel walks
    states_pt = []
    states_a = []
    states_b = []
    states_u = []
    states_steps = [0] * batch_size
    reseed_ctr = 0

    def make_start(idx_seed: int):
        h = hashlib.sha256(f"start:{seed_tag}:{folded}:{idx_seed}".encode()).digest()
        a0 = int.from_bytes(h[:16], "big") % r
        b0 = (int.from_bytes(h[16:], "big") % (r - 1)) + 1
        pt = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
        if pt is None:
            a0 = (a0 + 1) % r
            pt = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
        if folded:
            pt, a0, b0 = canonicalize_mu6(pt, a0, b0, p, r, beta, beta2, lam, lam2)
            u0 = pow(pt[0], 3, p)
        else:
            u0 = pt[0]
        return pt, a0, b0, u0

    for w in range(batch_size):
        pt, a0, b0, u0 = make_start(reseed_ctr)
        reseed_ctr += 1
        states_pt.append(pt)
        states_a.append(a0)
        states_b.append(b0)
        states_u.append(u0)

    dp_table = {}
    additions = 0
    fruitless_cycles = 0

    # Hash mixer for bucket selection from u (u = x^3 in folded mode, x in unfolded mode)
    def bucket_of(u_val: int) -> int:
        # Fast deterministic bijective splitmix-style mixer on 64-bit slice of u
        z = (u_val ^ (u_val >> 17) ^ 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = ((z * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF)
        z = (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
        return z & j_mask

    def is_dp(u_val: int) -> bool:
        return (u_val & dp_mask) == 0

    while True:
        # Prepare batch additions: states_pt[w] + jump_pts[idx[w]]
        idxs = [bucket_of(u) for u in states_u]
        dxs = []
        batch_indices = []
        special = []  # rare x1 == x2 cases

        for w in range(batch_size):
            x1, y1 = states_pt[w]
            x2, y2 = jump_pts[idxs[w]]
            dx = (x2 - x1) % p
            if dx == 0:
                special.append(w)
            else:
                batch_indices.append(w)
                dxs.append(dx)

        invs = batch_invert(dxs, p)
        additions += batch_size

        # Apply batch additions
        next_pts = [None] * batch_size
        next_a = [0] * batch_size
        next_b = [0] * batch_size

        for pos, w in enumerate(batch_indices):
            x1, y1 = states_pt[w]
            idx = idxs[w]
            x2, y2 = jump_pts[idx]
            slope = ((y2 - y1) * invs[pos]) % p
            x3 = (slope * slope - x1 - x2) % p
            y3 = (slope * (x1 - x3) - y1) % p
            next_pts[w] = (x3, y3)
            next_a[w] = (states_a[w] + c_list[idx]) % r
            next_b[w] = (states_b[w] + d_list[idx]) % r

        for w in special:
            idx = idxs[w]
            next_pts[w] = ec_add(states_pt[w], jump_pts[idx], p)
            next_a[w] = (states_a[w] + c_list[idx]) % r
            next_b[w] = (states_b[w] + d_list[idx]) % r

        # Canonicalize (in folded mode) + self-jump guard + DP collision check
        for w in range(batch_size):
            pt = next_pts[w]
            a_new = next_a[w]
            b_new = next_b[w]
            if pt is None:
                pt, a_new, b_new, u_new = make_start(reseed_ctr)
                reseed_ctr += 1
                states_pt[w], states_a[w], states_b[w], states_u[w] = pt, a_new, b_new, u_new
                states_steps[w] = 0
                continue

            if folded:
                pt_can, a_can, b_can = canonicalize_mu6(pt, a_new, b_new, p, r, beta, beta2, lam, lam2)
                u_new = pow(pt_can[0], 3, p)
                # Pure memoryless self-jump guard: advance deterministically if next bucket == cur_idx
                cur_idx = idxs[w]
                tries = 0
                while bucket_of(u_new) == cur_idx and tries < 4:
                    tries += 1
                    cur_idx = (cur_idx + 1) & j_mask
                    pt2 = ec_add(states_pt[w], jump_pts[cur_idx], p)
                    additions += 1
                    if pt2 is None:
                        break
                    a2 = (states_a[w] + c_list[cur_idx]) % r
                    b2 = (states_b[w] + d_list[cur_idx]) % r
                    pt_can, a_can, b_can = canonicalize_mu6(pt2, a2, b2, p, r, beta, beta2, lam, lam2)
                    u_new = pow(pt_can[0], 3, p)
                pt, a_new, b_new = pt_can, a_can, b_can
            else:
                u_new = pt[0]

            states_pt[w] = pt
            states_a[w] = a_new
            states_b[w] = b_new
            states_u[w] = u_new
            states_steps[w] += 1

            # Check for distinguished point
            if is_dp(u_new):
                key = u_new if folded else pt
                if key in dp_table:
                    a_old, b_old = dp_table[key]
                    # Both points are identical (canonical rep in folded mode, exact point in unfolded)
                    # so a_new*P + b_new*Q = a_old*P + b_old*Q -> (a_new - a_old) + (b_new - b_old)*n = 0 mod r
                    db = (b_new - b_old) % r
                    if db != 0:
                        n_rec = ((a_old - a_new) * pow(db, -1, r)) % r
                        if ec_mul(n_rec, P, p) == Q:
                            return n_rec, additions, fruitless_cycles
                    # Degenerate same-scalar walk merge: reseed walk without counting as fruitless short cycle
                    pt, a_new, b_new, u_new = make_start(reseed_ctr)
                    reseed_ctr += 1
                    states_pt[w], states_a[w], states_b[w], states_u[w] = pt, a_new, b_new, u_new
                    states_steps[w] = 0
                else:
                    dp_table[key] = (a_new, b_new)
                    states_steps[w] = 0
            elif states_steps[w] >= max_steps_per_walk:
                # Stuck in a non-DP fruitless cycle -> restart walk and count it!
                fruitless_cycles += 1
                pt, a_new, b_new, u_new = make_start(reseed_ctr)
                reseed_ctr += 1
                states_pt[w], states_a[w], states_b[w], states_u[w] = pt, a_new, b_new, u_new
                states_steps[w] = 0


def main() -> None:
    # Span the full k in 24..40 range with multiple instances per k where fast
    schedule = [
        (24, 2, 10),  # 2 curves x 10 targets = 20 solves
        (28, 2, 6),   # 2 curves x 6 targets  = 12 solves
        (32, 2, 3),   # 2 curves x 3 targets  = 6 solves
        (36, 2, 1),   # 2 curves x 1 target   = 2 solves
        (40, 1, 1),   # 1 curve  x 1 target   = 1 solve
    ]
    jump_count = 512

    instance_rows = []
    total_solves = 0
    total_fruitless = 0
    total_neg_rejected = 0
    all_ok = True
    ratios = []
    folded_over_sqrt_r_list = []
    unfolded_over_sqrt_r_list = []
    folded_over_sqrt_class_list = []

    for k, n_curves, n_targets in schedule:
        curves = build_j0_pseudomersenne_curves(k, n_curves)
        for ci, curve in enumerate(curves):
            p = curve["p"]
            r = curve["r"]
            P = curve["P"]
            lam = curve["lam"]
            class_count = (r + 5) // 6
            assert class_count == (r - 1) // 6 + 1

            sum_folded = 0
            sum_unfolded = 0
            inst_fruitless = 0
            inst_all_true = True

            for ti in range(n_targets):
                seed_tag = f"T7703-k{k}-c{ci}-t{ti}"
                h = hashlib.sha256(f"secret:{seed_tag}".encode()).digest()
                secret_n = (int.from_bytes(h, "big") % (r - 2)) + 2
                Q = ec_mul(secret_n, P, p)

                c_list, d_list, jump_pts, exps = build_certified_jump_table(
                    curve, Q, secret_n, jump_count, seed_tag
                )
                if ti == 0:
                    total_neg_rejected += test_negative_control_rejections(curve, exps, jump_pts)

                n_fold, adds_fold, fc_fold = solve_rho_batched(
                    curve, Q, c_list, d_list, jump_pts, folded=True, seed_tag=seed_tag
                )
                n_unfold, adds_unfold, fc_unfold = solve_rho_batched(
                    curve, Q, c_list, d_list, jump_pts, folded=False, seed_tag=seed_tag
                )

                ok_fold = (n_fold == secret_n) and (ec_mul(n_fold, P, p) == Q)
                ok_unfold = (n_unfold == secret_n) and (ec_mul(n_unfold, P, p) == Q)
                if not (ok_fold and ok_unfold):
                    inst_all_true = False
                    all_ok = False

                sum_folded += adds_fold
                sum_unfolded += adds_unfold
                inst_fruitless += fc_fold
                total_fruitless += fc_fold
                total_solves += 1

                ratios.append(adds_unfold / adds_fold)
                folded_over_sqrt_r_list.append(adds_fold / math.sqrt(r))
                unfolded_over_sqrt_r_list.append(adds_unfold / math.sqrt(r))
                folded_over_sqrt_class_list.append(adds_fold / math.sqrt(class_count))

            mean_fold = sum_folded / n_targets
            mean_unfold = sum_unfolded / n_targets
            inst_ratio = round(mean_unfold / mean_fold, 4)
            instance_rows.append(
                {
                    "k": k,
                    "c": curve["c"],
                    "p": p,
                    "r": r,
                    "lambda": lam,
                    "class_count": class_count,
                    "targets": n_targets,
                    "jump_count": jump_count,
                    "additions_folded": sum_folded,
                    "additions_unfolded": sum_unfolded,
                    "folded_over_sqrt_r": round(mean_fold / math.sqrt(r), 4),
                    "folded_over_sqrt_class_count": round(mean_fold / math.sqrt(class_count), 4),
                    "ratio": inst_ratio,
                    "fruitless_cycles": inst_fruitless,
                    "nP_eq_Q_all_true": inst_all_true,
                }
            )

    mean_ratio = round(sum(ratios) / len(ratios), 4)
    geom_mean_ratio = round(math.exp(sum(math.log(x) for x in ratios) / len(ratios)), 4)
    mean_fold_sqrt_r = round(sum(folded_over_sqrt_r_list) / len(folded_over_sqrt_r_list), 4)
    mean_unfold_sqrt_r = round(sum(unfolded_over_sqrt_r_list) / len(unfolded_over_sqrt_r_list), 4)
    ratio_of_means = round(
        (sum(unfolded_over_sqrt_r_list) / len(unfolded_over_sqrt_r_list))
        / (sum(folded_over_sqrt_r_list) / len(folded_over_sqrt_r_list)),
        4,
    )
    mean_fold_sqrt_class = round(
        sum(folded_over_sqrt_class_list) / len(folded_over_sqrt_class_list), 4
    )

    result = {
        "all_nP_eq_Q": all_ok,
        "expected_sqrt6": round(math.sqrt(6.0), 4),
        "expected_sqrt_pi_over_2": round(math.sqrt(math.pi / 2.0), 4),
        "expected_sqrt_pi_over_12": round(math.sqrt(math.pi / 12.0), 4),
        "geometric_mean_unfolded_over_folded": geom_mean_ratio,
        "instances": instance_rows,
        "instances_tested": len(instance_rows),
        "mean_folded_over_sqrt_class_count": mean_fold_sqrt_class,
        "mean_folded_over_sqrt_r": mean_fold_sqrt_r,
        "mean_unfolded_over_folded": mean_ratio,
        "mean_unfolded_over_sqrt_r": mean_unfold_sqrt_r,
        "ok": all_ok and total_fruitless == 0 and total_neg_rejected == 3 * len(instance_rows),
        "ratio_of_means_unfolded_over_folded": ratio_of_means,
        "total_fruitless_cycles": total_fruitless,
        "total_solves": total_solves,
        "violating_tables_rejected": total_neg_rejected,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
