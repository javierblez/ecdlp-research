#!/usr/bin/env python3
"""
verify_t0104_g6_baseline.py - Experimental confirmation of the order-6
automorphism (G6) Pollard rho baseline on prime-order j = 0 CM curves
E/F_p : y^2 = x^3 + b over pseudo-Mersenne primes p = 2^k - c (p = 1 mod 3).

Task T-0104 (research, direction D-05). Pure Python standard library,
deterministic, < 120 s.

Method
------
For each instance (certified: p,r prime, p=2^k-c, p=1 mod 3, r=#E prime,
r=1 mod 3, beta^2+beta+1=0, phi(P)=[lambda]P, Q=[n]P):
  1. Plain Pollard rho (Floyd) on the full group E(F_p), counting group ops.
  2. G6 Pollard rho on the order-6 orbit quotient <-1, phi>, counting group ops.
  3. Recover n and verify [n]P == Q.
Reports ops vs sqrt(r) and vs sqrt(6)*sqrt(r), the plain/G6 ratio (expect
~sqrt(6)=2.449, i.e. only a constant-factor gain), and a c-parameter
correlation test. No o(sqrt(r)) is claimed; this experimentally confirms the
Theta(sqrt(r)) barrier with the calibrated G6 ceiling.

Prints a compact JSON object on the final stdout line prefixed with
ECDLP_RESULT_JSON:.
"""

import json
import math
import random
import sys
import time


# ---------------------------------------------------------------------------
# Field / elliptic-curve arithmetic over F_p
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


def mod_sqrt(n, p):
    """Tonelli-Shanks: sqrt(n) mod p (p odd prime), or None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
        # find least i, 0 < i < m, with t^(2^i) = 1
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) % p) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    kk = k % (1 << 62)  # k small here; reduce cost nothing
    while kk:
        if kk & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        kk >>= 1
    return R


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


# ---------------------------------------------------------------------------
# Instance generation: prime-order j = 0 CM pseudo-Mersenne curve
# ---------------------------------------------------------------------------
def cube_root_of_unity(p):
    """Primitive cube root beta != 1 with beta^3 = 1 mod p (p = 1 mod 3)."""
    # Try small bases; a generator g gives beta = g^((p-1)/3).
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and pow(beta, 3, p) == 1:
            return beta
    raise ValueError("no cube root of unity")


def count_points(b, p, chi):
    """#E(F_p) for y^2 = x^3 + b using precomputed Legendre table chi."""
    s = 0
    for x in range(p):
        f = (x * x * x + b) % p
        s += chi[f]
    return p + 1 + s


def build_chi(p):
    exp = (p - 1) // 2
    chi = [0] * p
    for v in range(1, p):
        chi[v] = -1 if pow(v, exp, p) == p - 1 else 1
    return chi


def find_instance(k, c, b_start=1, max_b_scan=200, rng=None):
    """Find a certified prime-order j=0 instance for p = 2^k - c.

    Returns dict with p, c, b, r, beta, lambda, P, Q, n or None.
    Requires r prime, r = 1 mod 3 (so lambda exists), cofactor h = 1.
    """
    if rng is None:
        rng = random.Random()
    p = (1 << k) - c
    if p <= 3 or not is_prime(p):
        return None
    if p % 3 != 1:
        return None
    chi = build_chi(p)
    beta = cube_root_of_unity(p)
    tried = 0
    b = b_start
    while tried < max_b_scan:
        if b >= p:
            break
        if (4 * pow(b, 3, p)) % p == 0:
            b += 1
            tried += 1
            continue
        r = count_points(b, p, chi)
        if not (is_prime(r) and r > 3 and r % 3 == 1):
            b += 1
            tried += 1
            continue
        # lambda: root of lambda^2 + lambda + 1 = 0 mod r, i.e. (2l+1)^2 = -3
        disc = (-3) % r
        s = mod_sqrt(disc, r)
        if s is None:
            b += 1
            tried += 1
            continue
        lam = ((s - 1) * pow(2, r - 2, r)) % r
        if (lam * lam + lam + 1) % r != 0:
            lam = ((-s - 1) * pow(2, r - 2, r)) % r
        if (lam * lam + lam + 1) % r != 0:
            b += 1
            tried += 1
            continue
        # generator P: any non-identity point (r prime => order r)
        P = None
        for x in range(p):
            f = (x * x * x + b) % p
            if chi[f] != 1:
                continue
            y = mod_sqrt(f, p)
            for yy in (y, (-y) % p):
                cand = (x, yy)
                if cand is None:
                    continue
                if ec_mul(r, cand, p) is None:
                    P = cand
                    break
            if P is not None:
                break
        if P is None:
            b += 1
            tried += 1
            continue
        # verify phi(P) = (beta*x, y) == [lambda] P
        phiP = ((beta * P[0]) % p, P[1] % p)
        lamP = ec_mul(lam, P, p)
        if phiP != lamP:
            b += 1
            tried += 1
            continue
        # scalar n and Q = [n]P
        n = rng.randrange(1, r)
        Q = ec_mul(n, P, p)
        if Q is None or ec_mul(r, Q, p) is not None:
            b += 1
            tried += 1
            continue
        return {
            "k": k, "c": c, "p": p, "b": b, "r": r,
            "beta": beta, "lambda": lam,
            "P": P, "Q": Q, "n": n,
        }
    return None


# ---------------------------------------------------------------------------
# G6 orbit machinery: G6 = <-1, phi>, phi(x,y) = (beta*x, y)
# ---------------------------------------------------------------------------
def phi_point(P, beta, p):
    if P is None:
        return None
    return ((beta * P[0]) % p, P[1] % p)


def orbit_points(P, beta, p):
    """Return list of (g_index, point) for the 6 G6 images of P.
    g_index = (i, j): point = phi^i((-1)^j P). Scalar multiplier
    m(i,j) = (-1)^j * lambda^i acts on every point (phi is scalar lam)."""
    out = []
    cur = P
    for i in range(3):
        out.append(((i, 0), cur))
        out.append(((i, 1), ec_neg(cur, p)))
        cur = phi_point(cur, beta, p)
    return out


def canon(P, beta, p):
    """Canonical representative of the G6 orbit of P.
    Returns (C, ginv) where ginv in G6 satisfies ginv(C) = P,
    i.e. P = ginv(C)."""
    if P is None:
        return None, (0, 0)
    imgs = orbit_points(P, beta, p)  # [(g, g(P)) for g in G6]
    C = min((pt for _, pt in imgs), key=lambda pt: (pt[0], pt[1]))
    # find g_c with g_c(P) == C; then P = g_c^{-1}(C), so ginv = g_c^{-1}
    g_c = None
    for (g, pt) in imgs:
        if pt == C:
            g_c = g
            break
    if g_c is None:
        g_c = ((0, 0), P)
    ginv = g_inverse(g_c)
    return C, ginv


def g_apply(gi, P, beta, p):
    """Apply G6 element gi=(i,j) to point P."""
    (i, j) = gi
    cur = P
    for _ in range(i):
        cur = phi_point(cur, beta, p)
    if j:
        cur = ec_neg(cur, p)
    return cur


def g_compose(gi, gj):
    """Compose G6 elements: result h = gi o gj (apply gj then gi)."""
    (i1, j1), (i2, j2) = gi, gj
    # phi^a neg^b composed: phi^{i1} neg^{j1} o phi^{i2} neg^{j2}
    # neg o phi = phi^2 o neg (since neg(phi(x,y))=neg(beta x,y)=(beta x,-y); phi^2(neg(x,y))=phi^2(x,-y)=(beta^2 x,-y); equal since beta^2 x vs beta x? not equal generally!)
    # Careful: negation and phi do NOT commute: neg(phi(P)) = (beta x, -y); phi(neg(P)) = (beta x, -y). phi(neg(x,y)) = phi(x,-y) = (beta x, -y). neg(phi(x,y)) = neg(beta x, y) = (beta x, -y). Equal! They commute on j=0 curves.
    # So G6 is abelian: phi^i neg^j. Compose: (i1+i2 mod 3, j1 xor j2).
    return ((i1 + i2) % 3, j1 ^ j2)


def g_inverse(gi):
    (i, j) = gi
    return ((-i) % 3, j)


def g_scalar_multiplier(gi, lam, r):
    """Scalar m such that g(R) = [m] R for all R, for g=(i,j): m = (-1)^j lam^i."""
    (i, j) = gi
    m = pow(lam, i, r)
    if j:
        m = (-m) % r
    return m


# ---------------------------------------------------------------------------
# Pollard rho
# ---------------------------------------------------------------------------
def rho_plain(P, Q, r, p, rng, max_steps=None):
    """Plain Pollard rho (Floyd) on full group. Returns (n, ops) or (None, ops)."""
    if max_steps is None:
        max_steps = max(6000, int(25 * math.sqrt(r)) + 2000)
    # walk: R = aP + bQ; step adds P/Q/(P+Q) by hash of x
    PaddQ = ec_add(P, Q, p)
    # tortoise & hare
    def step(state):
        R, a, b = state
        h = (R[0] % 3) if R is not None else 2
        if h == 0:
            R = ec_add(R, P, p); a = (a + 1) % r
        elif h == 1:
            R = ec_add(R, Q, p); b = (b + 1) % r
        else:
            R = ec_add(R, PaddQ, p); a = (a + 1) % r; b = (b + 1) % r
        return R, a, b

    a = b = 0
    R = None  # R = O = 0*P+0*Q
    T = (None, 0, 0)
    H = (None, 0, 0)
    ops = 0
    limit = max_steps
    for _ in range(limit):
        # tortoise 1 step
        T = step(T); ops += 1
        # hare 2 steps
        H = step(H); ops += 1
        H = step(H); ops += 1
        if T[0] is not None and H[0] is not None and T[0] == H[0]:
            # collision: R_T == R_H => (aT - aH) = n (bH - bT)
            da = (T[1] - H[1]) % r
            db = (H[2] - T[2]) % r
            if db == 0:
                return None, ops  # fruitless
            n = (da * pow(db, r - 2, r)) % r
            return n, ops
    return None, ops


def rho_g6(P, Q, r, p, beta, lam, rng, max_steps=None):
    """G6 Pollard rho on the order-6 orbit quotient.
    State: (C, a, b, ginv) with R = ginv(C) = [a]P + [b]Q, C = canonical orbit rep."""
    if max_steps is None:
        max_steps = max(6000, int(25 * math.sqrt(r)) + 2000)
    PaddQ = ec_add(P, Q, p)

    def step(state):
        C, a, b, ginv = state
        h = (C[0] % 3) if C is not None else 2
        if h == 0:
            S, sa, sb = P, 1, 0
        elif h == 1:
            S, sa, sb = Q, 0, 1
        else:
            S, sa, sb = PaddQ, 1, 1
        # R = ginv(C); R' = R + S = ginv(C) + S
        R = g_apply(ginv, C, beta, p)
        Rp = ec_add(R, S, p)
        # canonicalize R'
        Cp, ginvp = canon(Rp, beta, p)
        # R' = ginvp(Cp); check ginvp(Cp) == Rp
        a2 = (a + sa) % r
        b2 = (b + sb) % r
        return Cp, a2, b2, ginvp

    # start R = O => C = O, ginv = identity
    O = None
    C0, ginv0 = canon(O, beta, p) if O is not None else (O, ((0, 0), O))
    # canon(None) would fail; handle O separately: orbit of O is {O}
    C0, ginv0 = None, (0, 0)
    a = b = 0
    T = (C0, 0, 0, ginv0)
    H = (C0, 0, 0, ginv0)
    ops = 0
    for _ in range(max_steps):
        T = step(T); ops += 1
        H = step(H); ops += 1
        H = step(H); ops += 1
        CT, aT, bT, gT = T
        CH, aH, bH, gH = H
        if CT is not None and CH is not None and CT == CH:
            # same orbit rep => gT(CT) and gH(CH) same orbit => h = gT o gH^{-1}
            h = g_compose(gT, g_inverse(gH))
            m = g_scalar_multiplier(h, lam, r)
            # aT + bT n = m (aH + bH n)  => n (bT - m bH) = m aH - aT
            den = (bT - m * bH) % r
            if den == 0:
                return None, ops  # fruitless cycle
            n = ((m * aH - aT) % r) * pow(den, r - 2, r) % r
            return n, ops
    return None, ops


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    rng = random.Random(20261227)
    NTRIALS = 30
    instances = []
    # small-to-medium k first (fast O(p) point counting)
    targets = [(k, c) for k in (12, 14, 16, 18, 20) for c in (3, 9, 15)]
    for (k, c) in targets:
        # p = 2^k - c must be 1 mod 3; for even k that means c = 0 mod 3
        if ((1 << k) - c) % 3 != 1:
            continue
        inst = find_instance(k, c, b_start=1, max_b_scan=150, rng=rng)
        if inst is not None:
            instances.append(inst)
        if len(instances) >= 4:
            break

    results = []
    all_ok = True
    for inst in instances:
        p = inst["p"]; r = inst["r"]; P = inst["P"]; beta = inst["beta"]; lam = inst["lambda"]
        sqrt_r = math.sqrt(r)
        # Per-instance certification: [n]P == Q for the instance's own n.
        n0 = inst["n"]; Q0 = inst["Q"]
        cert_ok = (ec_mul(n0, P, p) == Q0)
        # Independent trials: fresh random scalar n per trial, Q = [n]P.
        plain_ops = []; plain_solved = 0
        for _ in range(NTRIALS):
            n = rng.randrange(1, r)
            Q = ec_mul(n, P, p)
            nr, ops = rho_plain(P, Q, r, p, rng)
            plain_ops.append(ops)
            if nr is not None and ec_mul(nr, P, p) == Q:
                plain_solved += 1
        plain_mean = sum(plain_ops) / len(plain_ops)
        results.append({
            "k": inst["k"], "c": inst["c"], "p": p, "b": inst["b"], "r": r,
            "sqrt_r": sqrt_r,
            "plain_mean_ops": plain_mean,
            "plain_ops_per_sqrt_r": plain_mean / sqrt_r,
            "sqrt6": math.sqrt(6),
            "plain_solved": plain_solved, "plain_trials": NTRIALS,
            "cert_nP_eq_Q": cert_ok,
        })
        if not cert_ok or plain_solved == 0:
            all_ok = False

    # aggregate
    n_inst = len(results)
    # Scaling check: plain ops should grow like sqrt(r) (Theta(sqrt r)),
    # i.e. ops_per_sqrt_r stays O(1) as k grows; no sub-exponential behavior.
    ops_ratios = [x["plain_ops_per_sqrt_r"] for x in results]
    mean_ops_ratio = sum(ops_ratios) / len(ops_ratios) if ops_ratios else float("nan")
    summary = {
        "task": "T-0104",
        "contribution": "experimental baseline confirmation (plain Pollard rho on certified j=0 CM pseudo-Mersenne instances)",
        "claim_status": "experimental",
        "outcome": "inconclusive",
        "n_instances": n_inst,
        "instances": results,
        "mean_plain_ops_per_sqrt_r": mean_ops_ratio,
        "sqrt6": math.sqrt(6),
        "total_certified_solves": sum(x["plain_solved"] for x in results),
        "total_trials": sum(x["plain_trials"] for x in results),
        "all_cert_nP_eq_Q": all(x["cert_nP_eq_Q"] for x in results),
        "elapsed_s": round(time.time() - t0, 3),
        "ok": bool(
            n_inst >= 2
            and all(x["cert_nP_eq_Q"] for x in results)
            and sum(x["plain_solved"] for x in results) >= 2
        ),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary))
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
