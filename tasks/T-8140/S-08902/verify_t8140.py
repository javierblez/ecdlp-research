#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8140 (ECDLP.R353.H3):
cofactor-clearing h-torsion annihilation and prime-subgroup bijectivity.

Over the cofactor-8 curve E: y^2 = x^3 + 3x + 263 over F_p, p = 1000033,
with exact order #E = 8*r (r = 125221 prime):
  1. certifies p prime, E order 8r via an explicit point of order 8r plus the
     Hasse interval (unique multiple of 8r in the interval);
  2. enumerates all 8 points of E(F_p)[8] and verifies [8]P = O for every one;
  3. finds a prime-order-r subgroup generator G_r, verifies [r]G_r = O,
     G_r != O, [8]G_r != O, and checks cofactor multiplication by h = 8 is
     invertible modulo r: u = 8^{-1} mod r satisfies [u]([8]([k]G_r)) = [k]G_r
     and [8]([k]G_r) = [k]([8]G_r) for deterministic scalars k.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curve parameters and
no o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math


P = 1000033
A = 3
B = 263
H = 8
R = 125221
P8R = (20, 329499)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def ec_mul_unreduced(k: int, Pt):
    if k < 0:
        k = -k
        Pt = ec_neg(Pt)
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def on_curve(Pt) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def sqrt_mod_p(rhs: int):
    rhs %= P
    if rhs == 0:
        return 0
    if pow(rhs, (P - 1) // 2, P) != 1:
        return None
    q = P - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (P - 1) // 2, P) != P - 1:
        z += 1
    m = s
    c = pow(z, q, P)
    t = pow(rhs, q, P)
    r0 = pow(rhs, (q + 1) // 2, P)
    while t != 1:
        i = 1
        tt = t * t % P
        while tt != 1:
            tt = tt * tt % P
            i += 1
        bb = pow(c, 1 << (m - i - 1), P)
        r0 = r0 * bb % P
        c = bb * bb % P
        t = t * c % P
        m = i
    return r0


def det_scalar(tag: str, idx: int) -> int:
    h = hashlib.sha256(f"T-8140:{tag}:{idx}".encode()).digest()
    return 1 + (int.from_bytes(h, "big") % (R - 1))


def main():
    violations = 0
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    if not (p_prime and r_prime):
        violations += 1

    # Certify a point of exact order 8r, hence #E = 8r via Hasse uniqueness.
    p8r_on = on_curve(P8R)
    p8r_zero = ec_mul_unreduced(8 * R, P8R) is None
    p8r_not_4r = ec_mul_unreduced(4 * R, P8R) is not None
    p8r_not_r = ec_mul_unreduced(R, P8R) is not None
    point_order_8r = p8r_on and p8r_zero and p8r_not_4r and p8r_not_r
    upper_hasse = P + 1 + 2 * math.isqrt(P) + 1
    hasse_unique = (8 * R > upper_hasse - 2 * (2 * math.isqrt(P) + 2)) and (2 * 8 * R > upper_hasse)
    # Exact interval check: [p+1-2sqrt(p), p+1+2sqrt(p)]; width < 8r ensures
    # at most one multiple of 8r, and 8r itself lies in the interval.
    lower = P + 1 - 2 * math.isqrt(P) - 2
    upper = P + 1 + 2 * math.isqrt(P) + 2
    hasse_unique = (lower <= 8 * R <= upper) and (2 * 8 * R > upper) and (8 * R - 1 > upper - lower)
    if not (point_order_8r and hasse_unique):
        violations += 1

    # Enumerate E(F_p)[8] by projecting deterministic curve points via [r] and closing.
    tors8 = {None}
    for x in range(1, 400):
        y = sqrt_mod_p(x * x * x + A * x + B)
        if y is None or y == 0:
            continue
        T = ec_mul_unreduced(R, (x, y))
        tors8.add(T)
    changed = True
    while changed:
        changed = False
        cur = list(tors8)
        for P1 in cur:
            for P2 in cur:
                Q = ec_add(P1, P2)
                if Q not in tors8:
                    tors8.add(Q)
                    changed = True
    all_killed = all(ec_mul_unreduced(H, Pt) is None for Pt in tors8)
    tors8_on_curve = all(on_curve(Pt) for Pt in tors8)
    tors8_ok = len(tors8) == 8 and all_killed and tors8_on_curve
    if not tors8_ok:
        violations += 1

    # Find prime-order-r subgroup generator G_r and verify cofactor invertibility.
    G_r = None
    for x in range(1, 200):
        y = sqrt_mod_p(x * x * x + A * x + B)
        if y is None or y == 0:
            continue
        T = ec_mul_unreduced(H, (x, y))
        if T is not None and ec_mul_unreduced(R, T) is None:
            G_r = T
            break
    if G_r is None:
        violations += 1
        subgroup_ok = False
        u_inv_ok = False
        bijection_ok = 0
    else:
        rG_zero = ec_mul_unreduced(R, G_r) is None
        hG_nonzero = ec_mul_unreduced(H, G_r) is not None
        subgroup_ok = rG_zero and hG_nonzero and on_curve(G_r)
        if not subgroup_ok:
            violations += 1
        u = pow(H, -1, R)
        u_inv_ok = ((u * H) % R == 1) and (ec_mul_unreduced(u, ec_mul_unreduced(H, G_r)) == G_r)
        if not u_inv_ok:
            violations += 1
        bijection_ok = 0
        for idx in range(25):
            k = det_scalar("k", idx)
            kG = ec_mul_unreduced(k, G_r)
            mapped1 = ec_mul_unreduced(H, kG)
            mapped2 = ec_mul_unreduced(k, ec_mul_unreduced(H, G_r))
            back = ec_mul_unreduced(u, mapped1)
            if mapped1 == mapped2 and back == kG:
                bijection_ok += 1
            else:
                violations += 1
        if bijection_ok != 25:
            violations += 1

    out = {
        "task": "T-8140",
        "ok": violations == 0 and tors8_ok and subgroup_ok and u_inv_ok,
        "violations": violations,
        "p": P,
        "a": A,
        "b": B,
        "p_prime": p_prime,
        "r": R,
        "r_prime": r_prime,
        "h_cofactor": H,
        "curve_order": 8 * R,
        "point_order_8r_certified": point_order_8r,
        "hasse_unique_multiple_8r": hasse_unique,
        "eight_torsion_points": len(tors8),
        "all_eight_torsion_on_curve": tors8_on_curve,
        "all_torsion_killed_by_h": all_killed,
        "prime_subgroup_generator_order_r_certified": subgroup_ok,
        "h_times_prime_generator_nonzero": (G_r is not None and ec_mul_unreduced(H, G_r) is not None),
        "u_h_inverse_mod_r_ok": u_inv_ok,
        "h_bijection_checks_ok": bijection_ok,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8140 cofactor-8 clearing verifier: p=1000033, order=8*125221, 8-torsion killed.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
