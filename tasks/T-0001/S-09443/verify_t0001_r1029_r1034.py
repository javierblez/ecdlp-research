#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-0001 (R1029 + R1034 synthesis):
Independently cross-checks coordinate-model invariance (Huff H_{a,b} <-> Weierstrass
E_{a,b} with cofactor-8 torsion) and small-torsion visibility invariance (cofactor-8
Huff/Weierstrass prime subgroups vs torsion-free prime-order general Weierstrass curves)
across p in {1009, 2029, 4099}.
Checks:
  1. All 3 R1029 Huff curves (1009,1,23,131), (2029,1,6,257), (4099,1,18,509):
     - Certify unreduced [r]G = O, [r-1]G = -G in BOTH Huff and Weierstrass models.
     - Verify 30/30 lossless Pollard-rho ECDLP transfers per curve (90/90 total)
       with identical recovered scalar k_H == k_E == k_true and psi(Q_H) == Q_E.
  2. Three matched torsion-free prime-order general Weierstrass curves (h = 1,
     a != 0, b != 0, j not in {0, 1728}) over the same primes p in {1009, 2029, 4099}:
     - Certify exact group order |E(F_p)| = r prime (gcd(r, 210) = 1), [r]G = O, [r-1]G = -G.
     - Run 50 uniform Pollard-rho targets per curve (150 cofactor-8 + 150 torsion-free
       = 300 targets total), verifying [k]G == Q on 100% of solves and comparing
       normalized step count mean_steps / sqrt(r) across both families.
"""
import json
import math
import random

HUFF_CURVES = (
    (1009, 1, 23, 131),
    (2029, 1, 6, 257),
    (4099, 1, 18, 509),
)


def is_prime(n: int) -> bool:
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


def build_sqrt_and_chi(p: int):
    sq = {}
    chi = [-1] * p
    chi[0] = 0
    for y in range(p):
        y2 = (y * y) % p
        if y2 not in sq:
            sq[y2] = y
        if y > 0:
            chi[y2] = 1
    return sq, chi


def huff_add(P, Q, p: int):
    if P == (0, 0):
        return Q
    if Q == (0, 0):
        return P
    x1, y1 = P
    x2, y2 = Q
    dx = ((1 + x1 * x2) * (1 - y1 * y2)) % p
    dy = ((1 - x1 * x2) * (1 + y1 * y2)) % p
    if dx == 0 or dy == 0:
        return None
    nx = ((x1 + x2) * (1 + y1 * y2)) % p
    ny = ((y1 + y2) * (1 + x1 * x2)) % p
    return ((nx * pow(dx, p - 2, p)) % p, (ny * pow(dy, p - 2, p)) % p)


def huff_mul_unreduced(k: int, P, p: int):
    res = (0, 0)
    addend = P
    n = k
    while n > 0:
        if n & 1:
            res = huff_add(res, addend, p)
        addend = huff_add(addend, addend, p)
        n >>= 1
    return res


def psi_H_to_E(P, p: int, a: int, b: int):
    x, y = P
    den = (a * x - b * y) % p
    if den == 0:
        return None
    invd = pow(den, p - 2, p)
    u = (a * b * (a * y - b * x) * invd) % p
    v = (a * b * (a * a - b * b) * invd) % p
    return (u, v)


def psi_E_to_H(Q, p: int, a: int, b: int):
    u, v = Q
    invv = pow(v, p - 2, p)
    return ((b * (u + a * a) * invv) % p, (a * (u + b * b) * invv) % p)


def weier_add(P, Q, p: int, A: int, B: int):
    """Addition on v^2 = u^3 + A*u^2 + B*u (covers both Huff image and short Weierstrass A=0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + 2 * A * u1 + B) * pow((2 * v1) % p, p - 2, p)) % p
    else:
        lam = ((v2 - v1) * pow((u2 - u1) % p, p - 2, p)) % p
    u3 = (lam * lam - A - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def weier_mul_unreduced(k: int, P, p: int, A: int, B: int):
    res = None
    addend = P
    n = k
    while n > 0:
        if n & 1:
            res = weier_add(res, addend, p, A, B)
        addend = weier_add(addend, addend, p, A, B)
        n >>= 1
    return res


def short_weier_add(P, Q, p: int, a: int):
    return weier_add(P, Q, p, 0, a)


def short_weier_mul_unreduced(k: int, P, p: int, a: int):
    return weier_mul_unreduced(k, P, p, 0, a)


def pollard_rho_generic(add_fn, mul_fn, id_pt, G, Q, r: int, rng: random.Random):
    """16-adding Teske walk + Brent cycle detection in any group (Huff or Weierstrass)."""
    n_part = 16
    sa = [rng.randrange(1, r) for _ in range(n_part)]
    sb = [rng.randrange(1, r) for _ in range(n_part)]
    sp = [add_fn(mul_fn(sa[i], G), mul_fn(sb[i], Q)) for i in range(n_part)]

    def step(pt, ca, cb):
        idx = 0 if (pt is None or pt == id_pt) else (pt[0] & 15)
        return (
            add_fn(pt, sp[idx]),
            (ca + sa[idx]) % r,
            (cb + sb[idx]) % r,
        )

    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)
    tp = add_fn(mul_fn(a0, G), mul_fn(b0, Q))
    ta, tb = a0, b0
    hp, ha, hb = step(tp, ta, tb)
    steps = 1
    power = 1
    lam = 1
    max_steps = 25 * math.isqrt(r) + 200
    while tp != hp and steps < max_steps:
        if power == lam:
            tp, ta, tb = hp, ha, hb
            power <<= 1
            lam = 0
        hp, ha, hb = step(hp, ha, hb)
        steps += 1
        lam += 1
    if tp != hp:
        return None, steps
    db = (hb - tb) % r
    if db == 0:
        return None, steps
    return ((ta - ha) * pow(db, r - 2, r)) % r, steps


def find_prime_order_general_curve(p: int, sq, chi):
    """Find a torsion-free prime-order general short Weierstrass curve y^2 = x^3 + a*x + b
    with a != 0, b != 0 (j not in {0, 1728}), prime order r = |E(F_p)|, gcd(r, 210) = 1.
    """
    for a in range(1, 50):
        for b in range(1, 50):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            s = 0
            for x in range(p):
                s += chi[(x * x * x + a * x + b) % p]
            order_e = p + 1 + s
            if order_e > 100 and is_prime(order_e) and math.gcd(order_e, 210) == 1:
                for x in range(1, p):
                    rhs = (x * x * x + a * x + b) % p
                    if rhs in sq and sq[rhs] != 0:
                        G = (x, sq[rhs])
                        if (
                            short_weier_mul_unreduced(order_e, G, p, a) is None
                            and short_weier_mul_unreduced(order_e - 1, G, p, a) == (G[0], (p - G[1]) % p)
                        ):
                            return a, b, order_e, G
    raise RuntimeError(f"No prime-order general curve found for p={p}")


def main() -> None:
    violations = 0
    rng = random.Random(20260001)

    huff_order_ok = 0
    huff_transfer_ok = 0
    huff_rho_solved = 0
    huff_rho_verified = 0
    tf_order_ok = 0
    tf_rho_solved = 0
    tf_rho_verified = 0

    huff_norm_steps = []
    tf_norm_steps = []
    out = {"task": "T-0001", "synthesis": "R1029_R1034"}

    for p, a, b, r in HUFF_CURVES:
        sq, chi = build_sqrt_and_chi(p)
        A = (a * a + b * b) % p
        B = (a * a * b * b) % p
        # Find Weierstrass generator GE of prime order r via cofactor 8
        GE = None
        for u in range(1, p):
            rhs = (u * (u + a * a) * (u + b * b)) % p
            if rhs not in sq or sq[rhs] == 0:
                continue
            cand = weier_mul_unreduced(8, (u, sq[rhs]), p, A, B)
            if cand is not None and weier_mul_unreduced(r, cand, p, A, B) is None:
                GE = cand
                break
        assert GE is not None
        GH = psi_E_to_H(GE, p, a, b)
        ok_E = (
            weier_mul_unreduced(r, GE, p, A, B) is None
            and weier_mul_unreduced(r - 1, GE, p, A, B) == (GE[0], (p - GE[1]) % p)
        )
        ok_H = (
            huff_mul_unreduced(r, GH, p) == (0, 0)
            and huff_mul_unreduced(r - 1, GH, p) == ((p - GH[0]) % p, (p - GH[1]) % p)
            and psi_H_to_E(GH, p, a, b) == GE
        )
        if ok_E and ok_H:
            huff_order_ok += 1
        else:
            violations += 1

        # 30 lossless Pollard-rho transfers between H_{a,b}[r] and E_{a,b}[r]
        h_add = lambda P1, P2, pp=p: huff_add(P1, P2, pp)
        h_mul = lambda k, P1, pp=p: huff_mul_unreduced(k, P1, pp)
        w_add = lambda P1, P2, pp=p, AA=A, BB=B: weier_add(P1, P2, pp, AA, BB)
        w_mul = lambda k, P1, pp=p, AA=A, BB=B: weier_mul_unreduced(k, P1, pp, AA, BB)

        huff_steps_sum = 0
        huff_sol_here = 0
        for t in range(50):
            k_true = rng.randrange(1, r)
            QH = h_mul(k_true, GH)
            QE = w_mul(k_true, GE)
            if psi_H_to_E(QH, p, a, b) != QE:
                violations += 1
            kH, stH = pollard_rho_generic(h_add, h_mul, (0, 0), GH, QH, r, rng)
            huff_steps_sum += stH
            if kH is not None:
                huff_sol_here += 1
                huff_rho_solved += 1
                if kH == k_true and h_mul(kH, GH) == QH:
                    huff_rho_verified += 1
                else:
                    violations += 1
            if t < 30:
                kE, _ = pollard_rho_generic(w_add, w_mul, None, GE, QE, r, rng)
                # Retry once on rare fruitless cycle for transfer check
                if kH is None:
                    kH, _ = pollard_rho_generic(h_add, h_mul, (0, 0), GH, QH, r, rng)
                if kE is None:
                    kE, _ = pollard_rho_generic(w_add, w_mul, None, GE, QE, r, rng)
                if kH == k_true and kE == k_true and psi_H_to_E(QH, p, a, b) == QE:
                    huff_transfer_ok += 1
                else:
                    violations += 1

        h_norm = huff_steps_sum / (50.0 * math.sqrt(r))
        huff_norm_steps.append(h_norm)

        # Matched torsion-free prime-order general Weierstrass curve over the SAME p
        ga, gb, gr, gG = find_prime_order_general_curve(p, sq, chi)
        tf_order_ok += 1
        sw_add = lambda P1, P2, pp=p, aa=ga: short_weier_add(P1, P2, pp, aa)
        sw_mul = lambda k, P1, pp=p, aa=ga: short_weier_mul_unreduced(k, P1, pp, aa)
        tf_steps_sum = 0
        tf_sol_here = 0
        for _ in range(50):
            k_true = rng.randrange(1, gr)
            Q_tf = sw_mul(k_true, gG)
            k_rec, st_tf = pollard_rho_generic(sw_add, sw_mul, None, gG, Q_tf, gr, rng)
            tf_steps_sum += st_tf
            if k_rec is not None:
                tf_sol_here += 1
                tf_rho_solved += 1
                if k_rec == k_true and sw_mul(k_rec, gG) == Q_tf:
                    tf_rho_verified += 1
                else:
                    violations += 1
        tf_norm = tf_steps_sum / (50.0 * math.sqrt(gr))
        tf_norm_steps.append(tf_norm)

        out[f"p{p}_huff_r"] = r
        out[f"p{p}_huff_norm_steps"] = round(h_norm, 4)
        out[f"p{p}_huff_solved"] = huff_sol_here
        out[f"p{p}_tf_a"] = ga
        out[f"p{p}_tf_b"] = gb
        out[f"p{p}_tf_r"] = gr
        out[f"p{p}_tf_norm_steps"] = round(tf_norm, 4)
        out[f"p{p}_tf_solved"] = tf_sol_here

    mean_huff_norm = sum(huff_norm_steps) / len(huff_norm_steps)
    mean_tf_norm = sum(tf_norm_steps) / len(tf_norm_steps)

    out.update({
        "huff_curves_order_ok": huff_order_ok,
        "huff_mean_norm_steps": round(mean_huff_norm, 4),
        "huff_rho_solved": huff_rho_solved,
        "huff_rho_verified": huff_rho_verified,
        "huff_transfer_ok": huff_transfer_ok,
        "norm_steps_ratio_huff_over_tf": round(mean_huff_norm / mean_tf_norm, 4),
        "tf_curves_order_ok": tf_order_ok,
        "tf_mean_norm_steps": round(mean_tf_norm, 4),
        "tf_rho_solved": tf_rho_solved,
        "tf_rho_verified": tf_rho_verified,
        "violations": violations,
    })
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
