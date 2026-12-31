#!/usr/bin/env python3
"""T-10488: 3-AP count and sumset-size pseudorandomness of low-x interval subsets
on prime-order E(F_p) (pure stdlib).

Tests whether low-x coordinate interval subsets of prime-order elliptic curves
E(F_p) : y^2 = x^3 + x + b exhibit any non-random excess of three-term
arithmetic progressions (3-APs) or sumset-doubling compression relative to
matched random symmetric subsets.

For each p in {601, 809, 1009, 1201, 1409, 1601}, a = 1:
  * minimal b >= 1 with 4 + 27 b^2 != 0 (mod p) and r = #E(F_p) an odd prime != p
  * m = floor(sqrt(r)), k = 2m
  * A = all affine points over the m smallest x-coordinates (|A| = k = 2m, A = -A, O notin A)
  * exact T_3(A) = #{(P,Q,R) in A^3 : P + Q = 2R} via O(k^2) halving membership
  * S(A) = |A + A|
  * Fourier identity T_3(A) = (1/r) sum_t hat(t)^2 hat(2t mod r) within 1e-6
  * C = 50 matched random symmetric controls (m antipodal pairs sampled without
    replacement from the (r-1)/2 pairs {P,-P}, seed random.Random(20261231 + p))
  * per-curve z-scores (population std, ddof=0) and Stouffer pooled Z

Hypothesis (pseudorandomness / NO significant deviation):
  (1) T_3(A) >= 2m, T_3(A) == 0 mod 2, Fourier identity within 1e-6 on all 6 curves
  (2) |z_T3| <= 3.0 and |z_S| <= 3.0 per curve
  (3) |Z_T3| <= 2.5 and |Z_S| <= 2.5 pooled (Stouffer)

Prints {"ok": true} on successful completion (exit 0).
"""
import json
import math
import random
import sys
import time

PRIMES = [601, 809, 1009, 1201, 1409, 1601]
SEED_BASE = 20261231
C = 50
A_COEF = 1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    if e == p - 1:
        return -1
    return 1


def build_sqrt_table(p):
    """sqrt_table[D] = a root y with y^2 = D mod p, or -1 if none."""
    tab = [-1] * p
    for y in range(p):
        r = (y * y) % p
        if tab[r] == -1:
            tab[r] = y
    return tab


def ec_add(P, Q, p, a):
    """Elliptic-curve point addition. O is None."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P + (-P) = O
        # doubling
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def find_curve(p):
    """Minimal b>=1: nonsingular, r=#E(F_p) odd prime, r != p."""
    sqrt_tab = build_sqrt_table(p)
    for b in range(1, 100000):
        if (4 + 27 * b * b) % p == 0:
            continue
        total = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + A_COEF * x + b) % p
            lr = legendre(rhs, p)
            if lr == 0:
                total += 1
            elif lr == 1:
                total += 2
        r = total
        if r != p and r % 2 == 1 and is_prime(r):
            return b, r
    raise RuntimeError(f"No curve found for p={p}")


def build_group(p, b, r):
    """All affine points grouped by x, plus a generator and full dlog table."""
    sqrt_tab = build_sqrt_table(p)
    pts_by_x = {}
    all_pts = []
    for x in range(p):
        rhs = (x * x * x + A_COEF * x + b) % p
        if rhs == 0:
            all_pts.append((x, 0))
            pts_by_x[x] = [(x, 0)]
        elif legendre(rhs, p) == 1:
            y = sqrt_tab[rhs]
            pts = [(x, y), (x, (-y) % p)]
            pts_by_x[x] = pts
            all_pts.extend(pts)
    # generator: any non-identity point generates the prime-order group
    G = all_pts[0]
    # dlog table via repeated addition of G: multiples[n] = n*G for n=0..r
    multiples = [None]  # multiples[0] = O = 0*G
    cur = None
    for n in range(1, r + 1):
        cur = ec_add(cur, G, p, A_COEF)  # cur = n*G
        multiples.append(cur)            # multiples[n] = n*G
    # multiples[r] = r*G = O = None, consistent with multiples[0]
    dlog = {multiples[n]: n for n in range(r)}  # dlog[O]=0, dlog[G]=1, ..., dlog[(r-1)G]=r-1
    return pts_by_x, G, multiples, dlog, all_pts


def run_curve(p):
    b, r = find_curve(p)
    m = math.isqrt(r)  # floor(sqrt(r)) exactly
    k = 2 * m
    pts_by_x, G, multiples, dlog, all_pts = build_group(p, b, r)

    valid_xs = sorted(pts_by_x.keys())
    assert len(valid_xs) == (r - 1) // 2, (p, len(valid_xs), r)
    assert len(all_pts) == r - 1

    # A: all affine points over the m smallest x-coordinates
    sel_xs = valid_xs[:m]
    A = []
    for x in sel_xs:
        A.extend(pts_by_x[x])
    Aset = set(A)

    # exact invariants
    assert len(A) == k == 2 * m
    assert all(ec_neg(P, p) in Aset for P in A)  # A = -A
    assert None not in Aset  # O not in A

    inv2 = (r + 1) // 2  # 2^{-1} mod r

    def T3(points):
        pset = set(points)
        count = 0
        for P in points:
            for Q in points:
                S = ec_add(P, Q, p, A_COEF)
                idxS = dlog[S]
                idxR = (idxS * inv2) % r
                R = multiples[idxR]
                if R in pset:
                    count += 1
        return count

    def sumset(points):
        sums = set()
        for P in points:
            for Q in points:
                sums.add(ec_add(P, Q, p, A_COEF))
        return len(sums)

    T3_A = T3(A)
    S_A = sumset(A)

    # Fourier identity check: T_3(A) = (1/r) sum_t hat(t)^2 hat(2t mod r)
    dlogs = [dlog[P] for P in A]
    fourier = 0.0
    for t in range(r):
        hat_t = 0.0
        for dl in dlogs:
            hat_t += math.cos(2.0 * math.pi * t * dl / r)
        hat_2t = 0.0
        for dl in dlogs:
            hat_2t += math.cos(2.0 * math.pi * ((2 * t) % r) * dl / r)
        fourier += hat_t * hat_t * hat_2t
    fourier /= r
    fourier_err = abs(T3_A - fourier)

    # controls: C=50 matched random symmetric subsets of size k = 2m
    # antipodal pairs {P, -P}; sample m pairs without replacement
    rng = random.Random(SEED_BASE + p)
    # build list of antipodal pairs (one representative each)
    seen = set()
    pair_reps = []
    for P in all_pts:
        if P in seen:
            continue
        rep = P
        pair_reps.append(rep)
        seen.add(P)
        seen.add(ec_neg(P, p))
    assert len(pair_reps) == (r - 1) // 2

    t3_controls = []
    s_controls = []
    for _ in range(C):
        chosen = rng.sample(range(len(pair_reps)), m)
        ctrl = []
        for pi in chosen:
            rep = pair_reps[pi]
            ctrl.append(rep)
            ctrl.append(ec_neg(rep, p))
        t3_controls.append(T3(ctrl))
        s_controls.append(sumset(ctrl))

    mu_t3 = sum(t3_controls) / C
    mu_s = sum(s_controls) / C
    sd_t3 = math.sqrt(sum((x - mu_t3) ** 2 for x in t3_controls) / C)  # ddof=0
    sd_s = math.sqrt(sum((x - mu_s) ** 2 for x in s_controls) / C)  # ddof=0
    z_t3 = (T3_A - mu_t3) / sd_t3 if sd_t3 > 0 else 0.0
    z_s = (S_A - mu_s) / sd_s if sd_s > 0 else 0.0

    return {
        "p": p,
        "b": b,
        "r": r,
        "m": m,
        "k": k,
        "n_valid_x": len(valid_xs),
        "T3_A": T3_A,
        "S_A": S_A,
        "T3_ge_k": T3_A >= k,
        "T3_even": T3_A % 2 == 0,
        "fourier_err": fourier_err,
        "fourier_ok": fourier_err < 1e-6,
        "mu_t3": mu_t3,
        "sd_t3": sd_t3,
        "mu_s": mu_s,
        "sd_s": sd_s,
        "z_t3": z_t3,
        "z_s": z_s,
        "t3_controls": t3_controls,
        "s_controls": s_controls,
    }


def main():
    t0 = time.time()
    rows = []
    for p in PRIMES:
        rows.append(run_curve(p))
        print(json.dumps(rows[-1]))

    z_t3s = [r["z_t3"] for r in rows]
    z_ss = [r["z_s"] for r in rows]
    Z_t3 = sum(z_t3s) / math.sqrt(6)
    Z_s = sum(z_ss) / math.sqrt(6)
    max_zt3 = max(abs(z) for z in z_t3s)
    max_zs = max(abs(z) for z in z_ss)

    c1 = all(
        r["T3_ge_k"] and r["T3_even"] and r["fourier_ok"] for r in rows
    )
    c2 = (max_zt3 <= 3.0) and (max_zs <= 3.0)
    c3 = (abs(Z_t3) <= 2.5) and (abs(Z_s) <= 2.5)
    supports = c1 and c2 and c3

    failing = []
    for r in rows:
        if not (r["T3_ge_k"] and r["T3_even"] and r["fourier_ok"]):
            failing.append((r["p"], "invariants"))
        if abs(r["z_t3"]) > 3.0:
            failing.append((r["p"], "z_t3", r["z_t3"]))
        if abs(r["z_s"]) > 3.0:
            failing.append((r["p"], "z_s", r["z_s"]))
    if abs(Z_t3) > 2.5:
        failing.append(("pooled", "Z_t3", Z_t3))
    if abs(Z_s) > 2.5:
        failing.append(("pooled", "Z_s", Z_s))

    print("--- POOLED ---")
    print(json.dumps({
        "z_t3": z_t3s,
        "z_s": z_ss,
        "Z_T3": Z_t3,
        "Z_S": Z_s,
        "max_abs_z_t3": max_zt3,
        "max_abs_z_s": max_zs,
        "clause1_invariants_all": c1,
        "clause2_per_curves_thresholds": c2,
        "clause3_pooled_thresholds": c3,
        "failing": failing,
        "supports": supports,
        "elapsed_s": round(time.time() - t0, 3),
    }))
    print("VERDICT:", "SUPPORTS" if supports else "REFUTES")
    sys.stdout.flush()
    print(json.dumps({"ok": True}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
