#!/usr/bin/env python3
"""
verify_t10468.py — Independent verification of T-10468 (D-08).

Smart-type formal-group residue cocycle obstruction and scalar pseudorandomness
on 12 deterministic non-anomalous prime-order curves E/F_p : y^2 = x^3 + x + b.

For each p in {101,...,157}, a = 1, minimal b >= 1 with r = #E(F_p) prime, r != p:
  (1) L(-P) == -L(P) mod p for all r-1 affine points (generator P0 = minimal x,
      then minimal y; every non-O point generates the prime-order group);
  (2) exact cocycle identity L(P+Q) - L(P) - L(Q) == r * t(c)/p mod p
      over 200 deterministic non-canceling pairs per curve, where
      c = ~(P+Q) - ~P - ~Q in E_1(Z/p^2Z) (equivalently lhs == -r*t(c')/p for
      c' = ~P + ~Q - ~(P+Q); the sign of c is a convention since t(-c) = -t(c)),
      L(P) = t([r]P~)/p mod p;
  (3) |z_lin| <= 3.5 per curve over k = 1..(r-1)/2, pooled signed Stouffer
      |Z_lin| <= 2.5, and M_p = max_c (r-1)^-1/2 |sum_k e(2*pi*i*c*L([k]P0)/p)| <= 4.5.

Arithmetic over Z/p^2Z uses only unit denominators mod p except sums landing in
E_1 (sum reduces to O mod p). For U + V in E_1 with U mod p = -V mod p =
(x_bar, y_bar), y_bar != 0:  t(U+V)/p = ((x_V - x_U)/p mod p) * (2*y_bar)^-1 mod p.
This follows from the line-through-U-and-V computation mod p^2 (the naive
projective addition formula degenerates over Z/p^2Z on E_1). Pure stdlib Python 3.
"""

import cmath
import json
import math

A = 1
PS = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
PAIRS_PER_CURVE = 200


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(x, p):
    v = pow(x % p, (p - 1) // 2, p)
    if v == p - 1:
        return -1
    return v


def curve_order(p, a, b):
    total = 1  # point at infinity
    for x in range(p):
        fx = (x * x * x + a * x + b) % p
        total += 1 + legendre(fx, p)
    return total


def inv_mod(u, m):
    return pow(u % m, -1, m)


def add_affine(x1, y1, x2, y2, a, p2, p):
    """P1 + P2 over Z/p^2Z (affine); requires x1 != x2 mod p (unit denom)."""
    m = ((y2 - y1) % p2) * inv_mod((x2 - x1) % p2, p2) % p2
    x3 = (m * m - x1 - x2) % p2
    y3 = (m * (x1 - x3) - y1) % p2
    return x3, y3


def dbl_affine(x, y, a, p2):
    """2P over Z/p^2Z (affine); requires 2y a unit mod p."""
    m = ((3 * x * x + a) % p2) * inv_mod(2 * y % p2, p2) % p2
    x3 = (m * m - 2 * x) % p2
    y3 = (m * (x - x3) - y) % p2
    return x3, y3


def add_affine_fp(x1, y1, x2, y2, a, p):
    m = ((y2 - y1) % p) * inv_mod((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return x3, y3


def dbl_affine_fp(x, y, a, p):
    m = ((3 * x * x + a) % p) * inv_mod(2 * y % p, p) % p
    x3 = (m * m - 2 * x) % p
    y3 = (m * (x - x3) - y) % p
    return x3, y3


def hensel_y(x, a, b, p, p2, y):
    """Unique Hensel lift y_tilde (y_tilde == y mod p) with y_tilde^2 = f(x) mod p^2."""
    fx = (x * x * x + a * x + b) % p2
    c = ((fx - y * y) // p) % p * inv_mod(2 * y % p, p) % p
    return (y + c * p) % p2


def e1_sum_t_over_p(U, V, p, p2):
    """
    U + V over Z/p^2Z where the sum lies in E_1 (U mod p = -V mod p != O).
    Returns t(U+V)/p mod p, t = -X*Y^{-1} the local parameter at O.

    Write U = (x_bar + p*u_U, y_bar + p*...), V = (x_bar + p*u_V, -y_bar + p*...)
    mod p^2 with both reducing to opposite points of y_bar != 0. The slope of the
    line through U and V has a pole of order 1; resolving the third intersection
    (which lies in E_1) gives t(U+V)/p = (u_V - u_U) * (2*y_bar)^-1 mod p.
    The naive projective addition formula degenerates over Z/p^2Z on E_1 and
    must NOT be used here.
    """
    x1, y1 = U
    x2, y2 = V
    if (x1 - x2) % p != 0:
        raise ValueError("E_1 sum requires x1 == x2 mod p")
    ybar = y1 % p
    if ybar == 0:
        raise ValueError("E_1 sum reduces to O only for non-2-torsion mod p")
    d = (x2 - x1) % p2          # divisible by p
    du = (d // p) % p           # u_V - u_U mod p
    return du * inv_mod(2 * ybar, p) % p


def run_curve(p):
    p2 = p * p
    # --- find minimal b >= 1 with nonsingular curve, prime order r != p ---
    b = 1
    while True:
        if (4 * A * A * A + 27 * b * b) % p != 0:
            r = curve_order(p, A, b)
            if r != p and is_prime(r):
                break
        b += 1

    # --- affine points mod p, generator P0 = min x, then min y ---
    pts = []
    for x in range(p):
        fx = (x * x * x + A * x + b) % p
        for y in range(p):
            if (y * y - fx) % p == 0:
                pts.append((x, y))
    pts.sort()
    P0 = pts[0]

    # --- affine multiples [k] P0 over F_p ---
    AX = [None] * (r + 1)
    AY = [None] * (r + 1)
    AX[1], AY[1] = P0
    for k in range(1, r - 1):
        if k == 1:
            AX[2], AY[2] = dbl_affine_fp(AX[1], AY[1], A, p)
        else:
            AX[k + 1], AY[k + 1] = add_affine_fp(AX[k], AY[k], AX[1], AY[1], A, p)

    # --- Hensel lifts of [k] P0 (x kept as the mod-p integer rep) ---
    hX = [None] * (r + 1)
    hY = [None] * (r + 1)
    for k in range(1, r):
        hX[k] = AX[k] % p2
        hY[k] = hensel_y(AX[k], A, b, p, p2, AY[k])

    # --- L([k] P0) = t([r] * HenselLift([k]P0)) / p mod p, k = 1..r-1 ---
    # Build [2]..[r-1] of the lift by good additions (only the last step,
    # [r-1]*lift + lift = [r]*lift, lands in E_1).
    L = [0] * (r + 1)
    for k in range(1, r):
        xk, yk = hX[k], hY[k]
        Xm, Ym = xk, yk                      # [1] * lift
        for j in range(1, r - 1):            # build [2]..[r-1] of the lift
            if j == 1:
                Xm, Ym = dbl_affine(Xm, Ym, A, p2)
            else:
                Xm, Ym = add_affine(Xm, Ym, xk, yk, A, p2, p)
        # [r]*lift = [r-1]*lift + lift : sum reduces to O mod p (E_1 case)
        L[k] = e1_sum_t_over_p((Xm, Ym), (xk, yk), p, p2)

    # --- (1) odd symmetry L(-P) = -L(P) over all r-1 points ---
    sym_violations = 0
    for k in range(1, r):
        if L[r - k] != (-L[k]) % p:
            sym_violations += 1

    # --- deterministic non-canceling pairs (i, j): i+j != 0 mod r, j != 0, j != i ---
    pairs = []
    i = 1
    while len(pairs) < PAIRS_PER_CURVE:
        ii = i % r
        j = (3 * i + 7) % r
        if ii != 0 and j != 0 and j != ii and (ii + j) % r != 0:
            pairs.append((ii, j))
        i += 1
        if i > 100 * r:  # safety
            break

    # --- (2) exact cocycle identity ---
    # Verified in the form L(P+Q) - L(P) - L(Q) == r * t(c_task)/p mod p with
    # c_task = ~(P+Q) - ~P - ~Q (equiv. lhs == -r*t(c)/p for c = ~P+~Q-~(P+Q);
    # the sign of c is a convention since t(-c) = -t(c)).
    cocycle_violations = 0
    cocycle_detail = []
    for (i, j) in pairs:
        m = (i + j) % r
        # S = ~[i] + ~[j] (good addition; sum reduces to [m]P0 != O mod p)
        Sx, Sy = add_affine(hX[i], hY[i], hX[j], hY[j], A, p2, p)
        # c_task = ~[m] - S : sum reduces to O mod p (E_1 case)
        # negation is (x, -y): x-coordinate stays Sx, so x_U == x_V mod p holds.
        t_c_over_p = e1_sum_t_over_p((hX[m], hY[m]), (Sx, (-Sy) % p2), p, p2)
        lhs = (L[m] - L[i] - L[j]) % p
        rhs = (r * t_c_over_p) % p
        if lhs != rhs:
            cocycle_violations += 1
            if len(cocycle_detail) < 5:
                cocycle_detail.append((i, j, lhs, rhs))

    # --- (3) scalar pseudorandomness statistics ---
    half = (r - 1) // 2
    ks = list(range(1, half + 1))
    ys = [L[k] for k in ks]
    mx = sum(ks) / half
    my = sum(ys) / half
    sxx = sum((k - mx) ** 2 for k in ks)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((k - mx) * (y - my) for k, y in zip(ks, ys))
    rho = sxy / math.sqrt(sxx * syy)
    z_lin = rho * math.sqrt(half - 2)

    def Phi(z):
        return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))

    p_two = 2.0 * (1.0 - Phi(abs(z_lin)))
    # Signed Stouffer z_i = Phi^-1(1 - p_two/2) with sign(rho) equals z_lin itself.
    z_stouffer_signed = z_lin

    # --- M_p: normalized maximum additive-character sum ---
    M_p = 0.0
    M_c = 1
    root = math.sqrt(r - 1)
    for c in range(1, p):
        s = 0j
        for k in range(1, r):
            s += cmath.exp(2j * math.pi * c * L[k] / p)
        mag = abs(s) / root
        if mag > M_p:
            M_p = mag
            M_c = c

    return {
        "p": p,
        "b": b,
        "r": r,
        "P0": P0,
        "sym_violations": sym_violations,
        "pairs_checked": len(pairs),
        "cocycle_violations": cocycle_violations,
        "cocycle_detail": cocycle_detail,
        "half": half,
        "rho": rho,
        "z_lin": z_lin,
        "p_two": p_two,
        "z_stouffer_signed": z_stouffer_signed,
        "M_p": M_p,
        "M_c": M_c,
    }


def main():
    results = []
    all_ok = True
    for p in PS:
        res = run_curve(p)
        results.append(res)
        ok_curve = (
            res["sym_violations"] == 0
            and res["cocycle_violations"] == 0
            and abs(res["z_lin"]) <= 3.5
            and res["M_p"] <= 4.5
        )
        all_ok = all_ok and ok_curve
        print(
            f"p={p} b={res['b']} r={res['r']} P0={res['P0']} "
            f"sym_viol={res['sym_violations']} cocyc_viol={res['cocycle_violations']} "
            f"rho={res['rho']:+.6f} z_lin={res['z_lin']:+.6f} "
            f"p2={res['p_two']:.6f} M_p={res['M_p']:.6f} (c={res['M_c']}) "
            f"{'PASS' if ok_curve else 'FAIL'}"
        )

    zs = [res["z_lin"] for res in results]
    Z_lin = sum(zs) / math.sqrt(len(PS))
    max_z = max(abs(z) for z in zs)
    max_M = max(res["M_p"] for res in results)
    total_sym = sum(res["sym_violations"] for res in results)
    total_cyc = sum(res["cocycle_violations"] for res in results)

    pooled_ok = abs(Z_lin) <= 2.5
    all_ok = all_ok and pooled_ok
    print(f"pooled signed Stouffer Z_lin = {Z_lin:+.6f} (|Z| <= 2.5: {pooled_ok})")
    print(f"max |z_lin| = {max_z:.6f}, max M_p = {max_M:.6f}")
    print(f"total odd-symmetry violations = {total_sym}")
    print(f"total cocycle violations = {total_cyc}")
    print(f"OVERALL: {'SUPPORTS' if all_ok else 'FAILS'}")

    out = {
        "ok": all_ok,
        "outcome": "supports" if all_ok else "fails",
        "curves": results,
        "Z_lin": Z_lin,
        "max_abs_z_lin": max_z,
        "max_M_p": max_M,
        "total_symmetry_violations": total_sym,
        "total_cocycle_violations": total_cyc,
        "pairs_per_curve": PAIRS_PER_CURVE,
        "thresholds": {"|z_lin|": 3.5, "|Z_lin|": 2.5, "M_p": 4.5},
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
