#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8769 (ECDLP.R1038.H3):
Tate-to-short-Weierstrass isomorphism psi and lossless prime-subgroup
ECDLP transfer across the 6 X_1(5)/X_1(7) curves over p in {1009,2029,4099}.

Curves (p, b, c, r) with N=5 for X_1(5) and N=7 for X_1(7):
  (1009,21,21,191), (2029,11,11,397), (4099,3,3,809),
  (1009,18,6,139), (2029,100,20,281), (4099,3150,210,571).

For each curve:
  - Enumerates all affine points of Tate normal form
    E_{b,c}: y^2 + (1-c) x y - b y = x^3 - b x^2 and checks group order N*r,
    exact rational N-torsion P_tor=(0,0) with unreduced [N]P_tor=O,
    prime-order subgroup generator G0 with unreduced [r]G0=O.
  - Exhaustively checks psi(x,y) = (36x+3b2, 108(2y+(1-c)x-b)) maps all
    affine points bijectively onto short Weierstrass
    Y^2 = X^3 - 27 c4 X - 54 c6, with both round-trip maps on 100% of affine
    points.
  - Verifies 200 seeded group-homomorphism checks
    psi(P +_T Q) = psi(P) +_SW psi(Q).
  - Runs BSGS in both Tate and mapped SW prime subgroups for 10 seeded
    secrets/curve (60 total), verifying exact recovery and lossless transfer.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

CURVES = (
    (1009, 21, 21, 191, 5),
    (2029, 11, 11, 397, 5),
    (4099, 3, 3, 809, 5),
    (1009, 18, 6, 139, 7),
    (2029, 100, 20, 281, 7),
    (4099, 3150, 210, 571, 7),
)
SEED = 8769
HOM_TRIALS = 200
BSGS_TRIALS = 10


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


def sqrt_mod(n, p):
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
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def inv(a, p):
    return pow(a % p, -1, p)


# ---------- Tate normal form E_{b,c}: y^2 + (1-c)xy - b y = x^3 - b x^2 ----------
def tate_on(P, b, c, p):
    if P is None:
        return True
    x, y = P
    return (y * y + (1 - c) * x * y - b * y
            - (x * x % p * x - b * x * x)) % p == 0


def tate_neg(P, b, c, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y - (1 - c) * x + b) % p)


def tate_add(P1, P2, b, c, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    if x1 == x2:
        if (y1 + y2 + a1 * x1 + a3) % p == 0:
            return None
        num = (3 * x1 * x1 + 2 * a2 * x1 - a1 * y1) % p
        den = (2 * y1 + a1 * x1 + a3) % p
        lam = num * inv(den, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    nu = (y1 - lam * x1) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - nu - a3) % p
    return (x3, y3)


def tate_mul(k, P, b, c, p):
    res = None
    addend = P
    n = k
    while n > 0:
        if n & 1:
            res = tate_add(res, addend, b, c, p)
        addend = tate_add(addend, addend, b, c, p)
        n >>= 1
    return res


def enumerate_tate(b, c, p):
    pts = []
    inv2 = (p + 1) // 2
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    for x in range(p):
        # y^2 + (a1 x + a3)y - (x^3 + a2 x^2)=0
        Bcoef = (a1 * x + a3) % p
        Ccoef = (-(x * x % p * x + a2 * x * x)) % p
        disc = (Bcoef * Bcoef - 4 * Ccoef) % p
        s = sqrt_mod(disc, p)
        if s is None:
            continue
        y1 = ((-Bcoef + s) * inv2) % p
        y2 = ((-Bcoef - s) * inv2) % p
        P1 = (x, y1)
        if tate_on(P1, b, c, p):
            pts.append(P1)
        if y2 != y1:
            P2 = (x, y2)
            if tate_on(P2, b, c, p):
                pts.append(P2)
    return pts


# ---------- short Weierstrass Y^2 = X^3 + A X + B ----------
def sw_on(P, A, B, p):
    if P is None:
        return True
    X, Y = P
    return (Y * Y - (X * X % p * X + A * X + B)) % p == 0


def sw_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def sw_add(P1, P2, A, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def sw_mul(k, P, A, p):
    res = None
    addend = P
    n = k
    while n > 0:
        if n & 1:
            res = sw_add(res, addend, A, p)
        addend = sw_add(addend, addend, A, p)
        n >>= 1
    return res


def invariants(b, c, p):
    b2 = ((1 - c) ** 2 - 4 * b) % p
    b4 = (-b * (1 - c)) % p
    b6 = (b * b) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-b2 ** 3 + 36 * b2 * b4 - 216 * b6) % p
    return b2, b4, b6, c4, c6


def psi_tate_to_sw(P, b, c, p, b2):
    if P is None:
        return None
    x, y = P
    X = (36 * x + 3 * b2) % p
    Y = (108 * (2 * y + (1 - c) * x - b)) % p
    return (X, Y)


def psi_inv_sw_to_tate(W, b, c, p, b2):
    if W is None:
        return None
    X, Y = W
    inv36 = inv(36, p)
    inv108 = inv(108, p)
    inv2 = inv(2, p)
    x = (X - 3 * b2) * inv36 % p
    y = (Y * inv108 - (1 - c) * x + b) * inv2 % p
    return (x, y)


def bsgs_prepare(gen, order, add_fn, neg_fn, mul_fn):
    m = math.isqrt(order - 1) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = add_fn(cur, gen)
    factor = neg_fn(mul_fn(m, gen))
    return m, table, factor


def bsgs_solve(target, order, prep, add_fn):
    m, table, factor = prep
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % order
        gamma = add_fn(gamma, factor)
    raise RuntimeError("BSGS failed")


def main():
    t0 = time.perf_counter()
    violations = 0
    rng_master = random.Random(SEED)
    out = {
        "task": "T-8769",
        "theorem": "ECDLP.R1038.H3",
        "seed": SEED,
        "curves_total": len(CURVES),
        "hom_trials_per_curve": HOM_TRIALS,
        "bsgs_trials_per_curve": BSGS_TRIALS,
        "no_ecdlp_security_claim": True,
    }
    total_affine = 0
    total_round_tate = 0
    total_round_sw = 0
    total_hom_ok = 0
    total_hom_total = 0
    total_bsgs_ok = 0
    total_bsgs_total = 0
    total_bijection_curves = 0
    total_rG0_ok = 0
    total_ptor_ok = 0

    for cid, (p, b, c, r, N) in enumerate(CURVES):
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        b2, b4, b6, c4, c6 = invariants(b, c, p)
        A = (-27 * c4) % p
        Bsw = (-54 * c6) % p
        disc = (4 * A * A * A + 27 * Bsw * Bsw) % p
        nonsing = disc != 0
        if not (p_prime and r_prime and nonsing):
            violations += 1

        pts = enumerate_tate(b, c, p)
        n_aff = len(pts)
        total_affine += n_aff
        order = n_aff + 1
        order_ok = (order == N * r)
        if not order_ok:
            violations += 1

        # P_tor = (0,0), exact order N with unreduced [N]P_tor=O
        Ptor = (0, 0)
        ptor_on = tate_on(Ptor, b, c, p)
        ptorN = tate_mul(N, Ptor, b, c, p)
        ptorNm1 = tate_mul(N - 1, Ptor, b, c, p)
        ptor_ok = (ptor_on and ptorN is None
                   and ptorNm1 == tate_neg(Ptor, b, c, p))
        if not ptor_ok:
            violations += 1
        total_ptor_ok += int(ptor_ok)

        # Find G0 of exact prime order r via [N]P
        G0 = None
        for Pt in pts:
            cand = tate_mul(N, Pt, b, c, p)
            if cand is not None and tate_mul(r, cand, b, c, p) is None:
                G0 = cand
                break
        if G0 is None:
            violations += 1
            rG0_ok = False
            Gsw = None
        else:
            rG0 = tate_mul(r, G0, b, c, p)
            rG0m1 = tate_mul(r - 1, G0, b, c, p)
            rG0_ok = (rG0 is None and rG0m1 == tate_neg(G0, b, c, p))
            if not rG0_ok:
                violations += 1
            Gsw = psi_tate_to_sw(G0, b, c, p, b2)
        total_rG0_ok += int(rG0_ok)

        # Exhaustive bijection and two-sided round-trips on all affine points
        image = {None}
        map_on_sw_ok = 0
        round_tate_ok = 0
        round_sw_ok = 0
        sw_affine_images = []
        for Pt in pts:
            W = psi_tate_to_sw(Pt, b, c, p, b2)
            if W is not None and sw_on(W, A, Bsw, p):
                map_on_sw_ok += 1
                sw_affine_images.append(W)
            else:
                violations += 1
            image.add(W)
            invW = psi_inv_sw_to_tate(W, b, c, p, b2)
            if invW == Pt:
                round_tate_ok += 1
            else:
                violations += 1
        # roundtrip SW->Tate->SW on all affine images and on all SW points
        sw_pts = list({psi_tate_to_sw(Pt, b, c, p, b2)
                       for Pt in pts if Pt is not None})
        sw_pt_set = set(sw_pts)
        # enumerate SW affine points to independently verify image coverage
        sw_all = []
        for X in range(p):
            rhs = (X * X % p * X + A * X + Bsw) % p
            Y = sqrt_mod(rhs, p)
            if Y is not None:
                sw_all.append((X, Y))
                if Y != 0:
                    sw_all.append((X, (-Y) % p))
        sw_all_set = set(sw_all)
        for W in sw_all:
            T = psi_inv_sw_to_tate(W, b, c, p, b2)
            W2 = psi_tate_to_sw(T, b, c, p, b2)
            if T is not None and tate_on(T, b, c, p) and W2 == W:
                round_sw_ok += 1
            else:
                violations += 1
        bijection_ok = (
            n_aff == len(sw_all)
            and len(image) == n_aff + 1
            and image - {None} == sw_all_set
            and map_on_sw_ok == n_aff
            and round_tate_ok == n_aff
            and round_sw_ok == len(sw_all)
        )
        if not bijection_ok:
            violations += 1
        total_bijection_curves += int(bijection_ok)
        total_round_tate += round_tate_ok
        total_round_sw += round_sw_ok

        # 200 seeded homomorphism checks psi(P +_T Q) = psi(P) +_SW psi(Q)
        hom_ok = 0
        for _ in range(HOM_TRIALS):
            P1 = pts[rng_master.randrange(n_aff)]
            P2 = pts[rng_master.randrange(n_aff)]
            S = tate_add(P1, P2, b, c, p)
            lhs = psi_tate_to_sw(S, b, c, p, b2)
            rhs = sw_add(psi_tate_to_sw(P1, b, c, p, b2),
                         psi_tate_to_sw(P2, b, c, p, b2), A, p)
            if lhs == rhs:
                hom_ok += 1
            else:
                violations += 1
        total_hom_ok += hom_ok
        total_hom_total += HOM_TRIALS

        # 10 seeded BSGS transfers per curve (both Tate and SW)
        bsgs_ok = 0
        if G0 is not None and Gsw is not None:
            add_t = lambda U, V: tate_add(U, V, b, c, p)
            neg_t = lambda U: tate_neg(U, b, c, p)
            mul_t = lambda k, U: tate_mul(k, U, b, c, p)
            prep_t = bsgs_prepare(G0, r, add_t, neg_t, mul_t)
            add_s = lambda U, V: sw_add(U, V, A, p)
            neg_s = lambda U: sw_neg(U, p)
            mul_s = lambda k, U: sw_mul(k, U, A, p)
            prep_s = bsgs_prepare(Gsw, r, add_s, neg_s, mul_s)
            for _ in range(BSGS_TRIALS):
                k_true = 1 + rng_master.randrange(r - 1)
                QT = tate_mul(k_true, G0, b, c, p)
                if QT is None or not tate_on(QT, b, c, p):
                    violations += 1
                    continue
                QS = psi_tate_to_sw(QT, b, c, p, b2)
                k_t = bsgs_solve(QT, r, prep_t, add_t)
                k_s = bsgs_solve(QS, r, prep_s, add_s)
                if (k_t == k_true and k_s == k_true
                        and QS == sw_mul(k_true, Gsw, A, p)):
                    bsgs_ok += 1
                else:
                    violations += 1
        else:
            violations += 1
        total_bsgs_ok += bsgs_ok
        total_bsgs_total += BSGS_TRIALS

        if not (order_ok and ptor_ok and rG0_ok and bijection_ok
                and hom_ok == HOM_TRIALS and bsgs_ok == BSGS_TRIALS):
            violations += 1

        out.update({
            f"c{cid}_p": p,
            f"c{cid}_b": b,
            f"c{cid}_c": c,
            f"c{cid}_N": N,
            f"c{cid}_r": r,
            f"c{cid}_p_prime_ok": p_prime,
            f"c{cid}_r_prime_ok": r_prime,
            f"c{cid}_nonsingular_ok": nonsing,
            f"c{cid}_order": order,
            f"c{cid}_exact_order_Nr_ok": order_ok,
            f"c{cid}_affine_points": n_aff,
            f"c{cid}_ptor_order_N_ok": ptor_ok,
            f"c{cid}_rG0_unreduced_ok": rG0_ok,
            f"c{cid}_bijection_ok": bijection_ok,
            f"c{cid}_roundtrip_tate_ok": round_tate_ok,
            f"c{cid}_roundtrip_sw_ok": round_sw_ok,
            f"c{cid}_hom_ok": hom_ok,
            f"c{cid}_hom_total": HOM_TRIALS,
            f"c{cid}_bsgs_ok": bsgs_ok,
            f"c{cid}_bsgs_total": BSGS_TRIALS,
        })

    out.update({
        "total_affine_points_checked": total_affine,
        "total_roundtrip_tate_ok": total_round_tate,
        "total_roundtrip_sw_ok": total_round_sw,
        "total_bijection_curves_ok": total_bijection_curves,
        "total_ptor_order_N_ok": total_ptor_ok,
        "total_rG0_unreduced_ok": total_rG0_ok,
        "total_hom_ok": total_hom_ok,
        "total_hom_total": total_hom_total,
        "total_bsgs_ok": total_bsgs_ok,
        "total_bsgs_total": total_bsgs_total,
        "violations": violations,
        "ok": (
            violations == 0
            and total_bijection_curves == len(CURVES)
            and total_hom_ok == 6 * HOM_TRIALS
            and total_bsgs_ok == 6 * BSGS_TRIALS
            and total_ptor_ok == len(CURVES)
            and total_rG0_ok == len(CURVES)
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8769 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
