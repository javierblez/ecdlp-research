#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8813 (ECDLP.R383.H1):
Montgomery B y^2 = x^3 + A x^2 + x <-> twisted Edwards
(A+2)u^2 + B v^2 = B + (A-2)u^2 v^2 via
  (u,v) = (x/y, (x-1)/(x+1)),
  (x,y) = ((1+v)/(1-v), (1+v)/((1-v)*u)).

Part 1: exhaustive verification on 5 small prime fields p=101,103,107,
109,113 with deterministic (A,B) satisfying A+2 square and A-2
non-square (so the completed map between all Montgomery projective
points and all affine twisted Edwards points is total and bijective).
For each field: exact bijection, two-sided round trips, and group
homomorphism phi(P+Q)=phi(P)+phi(Q) on every ordered pair of points.

Part 2: Curve25519 (p=2^255-19, A=486662, B=1) <-> Ed25519
(-X^2+Y^2 = 1 + d X^2 Y^2, d=-121665/121666).  Verifies the scaling
c^2=-(A+2) mod p sending the twisted-Edwards coordinate to standard
Ed25519, exact base-point mapping (9, y_C) -> (X_E,Y_E), and group /
discrete-log preservation on 10 seeded pairs and 10 seeded scalars.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

SEED = 8813
P255 = (1 << 255) - 19
A255 = 486662
B255 = 1
YC = 14781619447589544791020593568409986887264606134616475288964881837755586237401
XE = 15112221349535400772501151409588531511454012693041857206046113283949847762202
YE = 46316835694926478169428394003475163141307993866256225615783033603165251855960
D_STD = (-121665 * pow(121666, -1, P255)) % P255
C_SCALE = 51042569399160536130206135233146329284152202253034631822681833788666877215207


def is_prime_small(n):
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


def find_small_params():
    res = []
    for p in range(101, 300):
        if not is_prime_small(p):
            continue
        for A in range(1, 50):
            if A % p in (2, p - 2):
                continue
            if pow((A + 2) % p, (p - 1) // 2, p) != 1:
                continue
            if pow((A - 2) % p, (p - 1) // 2, p) != p - 1:
                continue
            if (A * A - 4) % p == 0:
                continue
            res.append((p, A, 1))
            break
        if len(res) >= 5:
            break
    return res


def mont_points(p, A, B):
    pts = []
    invB = pow(B, -1, p)
    for x in range(p):
        rhs = (x * x * x + A * x * x + x) % p
        y = sqrt_mod(rhs * invB % p, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def edw_points(p, A, B):
    a = (A + 2) * pow(B, -1, p) % p
    d = (A - 2) * pow(B, -1, p) % p
    pts = []
    for u in range(p):
        u2 = u * u % p
        for v in range(p):
            if (a * u2 + v * v - 1 - d * u2 * v * v) % p == 0:
                pts.append((u, v))
    return pts


def phi_small(M, p):
    if M is None:
        return (0, 1)
    x, y = M
    if x == 0 and y == 0:
        return (0, p - 1)
    return (x * pow(y, -1, p) % p,
            (x - 1) * pow((x + 1) % p, -1, p) % p)


def psi_small(E, p):
    u, v = E
    if (u, v) == (0, 1):
        return None
    if (u, v) == (0, p - 1):
        return (0, 0)
    x = (1 + v) * pow((1 - v) % p, -1, p) % p
    y = (1 + v) * pow(((1 - v) * u) % p, -1, p) % p
    return (x, y)


def madd_small(P, Q, p, A, B):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1)
               * pow((2 * B * y1) % p, -1, p) % p)
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def eadd_small(P, Q, p, A, B):
    a = (A + 2) * pow(B, -1, p) % p
    d = (A - 2) * pow(B, -1, p) % p
    u1, v1 = P
    u2, v2 = Q
    t = u1 * u2 % p * v1 % p * v2 % p
    den1 = (1 + d * t) % p
    den2 = (1 - d * t) % p
    if den1 == 0 or den2 == 0:
        raise ZeroDivisionError("twisted Edwards addition denominator vanished")
    u3 = (u1 * v2 + v1 * u2) % p * pow(den1, -1, p) % p
    v3 = (v1 * v2 - a * u1 * u2) % p * pow(den2, -1, p) % p
    return (u3, v3)


# ---------- Curve25519 / Ed25519 large field ----------
def madd255(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % P255 == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A255 * x1 + 1)
               * pow((2 * B255 * y1) % P255, -1, P255) % P255)
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P255, -1, P255) % P255
    x3 = (B255 * lam * lam - A255 - x1 - x2) % P255
    y3 = (lam * (x1 - x3) - y1) % P255
    return (x3, y3)


def mmul255(k, P):
    if P is None or k == 0:
        return None
    res = None
    q = P
    n = k
    while n:
        if n & 1:
            res = madd255(res, q)
        q = madd255(q, q)
        n >>= 1
    return res


def eadd255(P, Q):
    x1, y1 = P
    x2, y2 = Q
    t = x1 * x2 % P255 * y1 % P255 * y2 % P255
    den1 = (1 + D_STD * t) % P255
    den2 = (1 - D_STD * t) % P255
    x3 = (x1 * y2 + y1 * x2) % P255 * pow(den1, -1, P255) % P255
    y3 = (y1 * y2 + x1 * x2) % P255 * pow(den2, -1, P255) % P255
    return (x3, y3)


def emul255(k, P):
    res = (0, 1)
    q = P
    n = k
    while n:
        if n & 1:
            res = eadd255(res, q)
        q = eadd255(q, q)
        n >>= 1
    return res


def phi255(M):
    if M is None:
        return (0, 1)
    x, y = M
    u = x * pow(y, -1, P255) % P255
    v = (x - 1) * pow((x + 1) % P255, -1, P255) % P255
    return (C_SCALE * u % P255, v)


def psi255(E):
    X, Y = E
    u = X * pow(C_SCALE, -1, P255) % P255
    x = (1 + Y) * pow((1 - Y) % P255, -1, P255) % P255
    y = (1 + Y) * pow(((1 - Y) * u) % P255, -1, P255) % P255
    return (x, y)


def on_mont255(P):
    if P is None:
        return True
    x, y = P
    return (B255 * y * y - (x * x * x + A255 * x * x + x)) % P255 == 0


def on_ed255(P):
    x, y = P
    return (-x * x + y * y - 1
            - D_STD * x * x % P255 * y * y) % P255 == 0


def main():
    t0 = time.perf_counter()
    violations = 0
    params = find_small_params()
    if len(params) != 5:
        violations += 1

    out = {
        "task": "T-8813",
        "theorem": "ECDLP.R383.H1",
        "seed": SEED,
        "small_fields_total": len(params),
        "small_hom_pairs_total": 0,
        "small_hom_pairs_ok": 0,
        "small_bijections_ok": 0,
        "small_roundtrips_ok": 0,
        "no_ecdlp_security_claim": True,
    }

    for cid, (p, A, B) in enumerate(params):
        Mpts = [None] + mont_points(p, A, B)
        Epts = edw_points(p, A, B)
        Mset = set(Mpts)
        Eset = set(Epts)
        imgs = [phi_small(P, p) for P in Mpts]
        bijection_ok = (
            len(Mpts) == len(Epts)
            and len(set(imgs)) == len(Epts)
            and set(imgs) == Eset
        )
        rt_fwd = all(psi_small(phi_small(P, p), p) == P for P in Mpts)
        rt_inv = all(phi_small(psi_small(Q, p), p) == Q for Q in Epts)
        roundtrip_ok = rt_fwd and rt_inv
        pairs_total = len(Mpts) * len(Mpts)
        pairs_ok = 0
        try:
            for P in Mpts:
                phiP = phi_small(P, p)
                for Q in Mpts:
                    lhs = phi_small(madd_small(P, Q, p, A, B), p)
                    rhs = eadd_small(phiP, phi_small(Q, p), p, A, B)
                    if lhs == rhs:
                        pairs_ok += 1
                    else:
                        violations += 1
        except ZeroDivisionError:
            violations += 1
        hom_ok = pairs_ok == pairs_total
        if bijection_ok:
            out["small_bijections_ok"] += 1
        else:
            violations += 1
        if roundtrip_ok:
            out["small_roundtrips_ok"] += 1
        else:
            violations += 1
        out["small_hom_pairs_total"] += pairs_total
        out["small_hom_pairs_ok"] += pairs_ok
        out.update({
            f"s{cid}_p": p,
            f"s{cid}_A": A,
            f"s{cid}_B": B,
            f"s{cid}_mont_points_proj": len(Mpts),
            f"s{cid}_edw_points": len(Epts),
            f"s{cid}_bijection_ok": bijection_ok,
            f"s{cid}_roundtrip_ok": roundtrip_ok,
            f"s{cid}_hom_pairs_total": pairs_total,
            f"s{cid}_hom_pairs_ok": pairs_ok,
            f"s{cid}_hom_ok": hom_ok,
        })
        if not hom_ok:
            violations += 1

    # Curve25519 <-> Ed25519 base point and isomorphism checks
    c2_ok = (C_SCALE * C_SCALE % P255 == (-(A255 + 2)) % P255)
    d_formula_ok = (D_STD == (-(A255 - 2) * pow(A255 + 2, -1, P255)) % P255)
    M0 = (9, YC)
    base_on_mont = on_mont255(M0)
    base_ed_ok = on_ed255((XE, YE))
    mapped_base = phi255(M0)
    base_map_ok = (mapped_base == (XE, YE))
    roundtrip_base = (psi255((XE, YE)) == M0)

    rng = random.Random(SEED)
    pair_trials = 10
    pair_ok = 0
    for _ in range(pair_trials):
        a = rng.randrange(1, P255)
        b = rng.randrange(1, P255)
        P = mmul255(a, M0)
        Q = mmul255(b, M0)
        lhs = phi255(madd255(P, Q))
        rhs = eadd255(phi255(P), phi255(Q))
        if lhs == rhs:
            pair_ok += 1
        else:
            violations += 1

    scalar_trials = 10
    scalar_ok = 0
    for _ in range(scalar_trials):
        k = rng.randrange(1, P255)
        lhs = phi255(mmul255(k, M0))
        rhs = emul255(k, (XE, YE))
        if lhs == rhs:
            scalar_ok += 1
        else:
            violations += 1

    roundtrip_trials = 10
    roundtrip_ok = 0
    for _ in range(roundtrip_trials):
        k = rng.randrange(1, P255)
        P = mmul255(k, M0)
        if psi255(phi255(P)) == P:
            roundtrip_ok += 1
        else:
            violations += 1

    big_ok = (
        c2_ok and d_formula_ok and base_on_mont and base_ed_ok
        and base_map_ok and roundtrip_base
        and pair_ok == pair_trials
        and scalar_ok == scalar_trials
        and roundtrip_ok == roundtrip_trials
    )
    if not big_ok:
        violations += 1
    out.update({
        "curve25519_p_hex": hex(P255),
        "curve25519_A": A255,
        "curve25519_B": B255,
        "scale_c_square_neg_A_plus_2_ok": c2_ok,
        "ed25519_d_formula_ok": d_formula_ok,
        "curve25519_base_x": 9,
        "curve25519_base_y_hex": hex(YC),
        "ed25519_base_x_hex": hex(XE),
        "ed25519_base_y_hex": hex(YE),
        "curve25519_basepoint_on_curve_ok": base_on_mont,
        "ed25519_basepoint_on_curve_ok": base_ed_ok,
        "basepoint_maps_to_standard_ed25519_ok": base_map_ok,
        "basepoint_inverse_roundtrip_ok": roundtrip_base,
        "big_pair_hom_trials": pair_trials,
        "big_pair_hom_ok": pair_ok,
        "big_scalar_transfer_trials": scalar_trials,
        "big_scalar_transfer_ok": scalar_ok,
        "big_roundtrip_trials": roundtrip_trials,
        "big_roundtrip_ok": roundtrip_ok,
        "big_curve_isomorphism_ok": big_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and out["small_bijections_ok"] == 5
            and out["small_roundtrips_ok"] == 5
            and out["small_hom_pairs_ok"] == out["small_hom_pairs_total"]
            and big_ok
        ),
    })

    print("| small field | A | B | #M_proj | #E_aff | bijection | hom pairs |",
          file=sys.stderr)
    print("|---|---:|---:|---:|---:|---|---:|", file=sys.stderr)
    for cid, (p, A, B) in enumerate(params):
        print(
            f"| {p} | {A} | {B} | {out[f's{cid}_mont_points_proj']} | "
            f"{out[f's{cid}_edw_points']} | {out[f's{cid}_bijection_ok']} | "
            f"{out[f's{cid}_hom_pairs_ok']}/{out[f's{cid}_hom_pairs_total']} |",
            file=sys.stderr,
        )
    print(
        f"Curve25519 <-> Ed25519 basepoint exact={base_map_ok}, "
        f"pair hom={pair_ok}/{pair_trials}, scalar transfer={scalar_ok}/{scalar_trials}, "
        f"roundtrip={roundtrip_ok}/{roundtrip_trials}",
        file=sys.stderr,
    )

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8813 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
