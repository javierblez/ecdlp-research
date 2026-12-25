#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8550 (ECDLP.R407J0.H2):
Frobenius-distortion dihedral algebra over F_{p^2} = F_p[omega]/(omega^2 + omega + 1)
for p in {1019, 2027, 4091} on E_7(F_{p^2}): y^2 = x^3 + 7.
"""

import json
import random
import sys
import time

PRIMES = (1019, 2027, 4091)
B_PARAM = 7
POINTS_PER_PRIME = 200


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


# Elements of F_{p^2} = F_p[w]/(w^2 + w + 1) represented as (a, b) = a + b*w.
Fp2 = tuple[int, int]


def fp2_add(u: Fp2, v: Fp2, p: int) -> Fp2:
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u: Fp2, v: Fp2, p: int) -> Fp2:
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_neg(u: Fp2, p: int) -> Fp2:
    return ((-u[0]) % p, (-u[1]) % p)


def fp2_mul(u: Fp2, v: Fp2, p: int) -> Fp2:
    a, b = u
    c, d = v
    bd = b * d
    return ((a * c - bd) % p, (a * d + b * c - bd) % p)


def fp2_inv(u: Fp2, p: int) -> Fp2:
    a, b = u
    norm = (a * a - a * b + b * b) % p
    assert norm != 0, "Division by zero in F_{p^2}"
    inv_n = pow(norm, p - 2, p)
    return (((a - b) * inv_n) % p, ((-b) * inv_n) % p)


def fp2_pow(u: Fp2, e: int, p: int) -> Fp2:
    assert e >= 0
    res: Fp2 = (1, 0)
    base = u
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base, p)
        base = fp2_mul(base, base, p)
        e >>= 1
    return res


def fp2_find_nonresidue(p: int) -> Fp2:
    """Deterministically find a quadratic non-residue in F_{p^2}^*."""
    exp = (p * p - 1) // 2
    for b in range(1, p):
        for a in range(p):
            cand = (a, b)
            if fp2_pow(cand, exp, p) == (p - 1, 0):
                return cand
    raise RuntimeError("No quadratic non-residue found in F_{p^2}")


def fp2_sqrt(u: Fp2, p: int, qnr: Fp2) -> Fp2 | None:
    """Tonelli-Shanks square root in F_{p^2}."""
    if u == (0, 0):
        return (0, 0)
    order_m1 = p * p - 1
    if fp2_pow(u, order_m1 // 2, p) != (1, 0):
        return None
    q = order_m1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    c = fp2_pow(qnr, q, p)
    t = fp2_pow(u, q, p)
    r = fp2_pow(u, (q + 1) // 2, p)
    m = s
    while t != (1, 0):
        i = 1
        tmp = fp2_mul(t, t, p)
        while tmp != (1, 0):
            tmp = fp2_mul(tmp, tmp, p)
            i += 1
        b = fp2_pow(c, 1 << (m - i - 1), p)
        m = i
        c = fp2_mul(b, b, p)
        t = fp2_mul(t, c, p)
        r = fp2_mul(r, b, p)
    assert fp2_mul(r, r, p) == u
    return r


Point = tuple[Fp2, Fp2] | None


def on_curve(P: Point, p: int, b: int = B_PARAM) -> bool:
    if P is None:
        return True
    x, y = P
    lhs = fp2_mul(y, y, p)
    x2 = fp2_mul(x, x, p)
    x3 = fp2_mul(x2, x, p)
    rhs = fp2_add(x3, (b % p, 0), p)
    return lhs == rhs


def ec_neg(P: Point, p: int) -> Point:
    if P is None:
        return None
    return (P[0], fp2_neg(P[1], p))


def ec_add(P: Point, Q: Point, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_mul((3 % p, 0), fp2_mul(x1, x1, p), p)
        den = fp2_mul((2 % p, 0), y1, p)
        lam = fp2_mul(num, fp2_inv(den, p), p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p), p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p), y1, p)
    return (x3, y3)


def ec_scalar_mul_unreduced(k: int, P: Point, p: int) -> Point:
    """Unreduced binary double-and-add on E_7(F_{p^2}) (never reduces k mod group order)."""
    if k < 0:
        return ec_neg(ec_scalar_mul_unreduced(-k, P, p), p)
    if k == 0 or P is None:
        return None
    acc: Point = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = ec_add(acc, acc, p)
        if bit == "1":
            acc = P if acc is None else ec_add(acc, P, p)
    return acc


def psi_map(P: Point, p: int) -> Point:
    """Distortion map psi(x, y) = (omega * x, y) with omega = (0, 1)."""
    if P is None:
        return None
    x, y = P
    return (fp2_mul((0, 1), x, p), y)


def frob_map(P: Point, p: int) -> Point:
    """Genuine p-power Frobenius pi(x, y) = (x^p, y^p) via binary exponentiation in F_{p^2}."""
    if P is None:
        return None
    x, y = P
    return (fp2_pow(x, p, p), fp2_pow(y, p, p))


def verify_prime(p: int) -> dict[str, int]:
    assert is_prime(p) and p % 3 == 2
    m = (p - 2) // 3
    assert 3 * m + 2 == p

    # Certify irreducibility of t^2 + t + 1 over F_p
    roots_poly = sum(1 for t in range(p) if (t * t + t + 1) % p == 0)
    assert roots_poly == 0

    # Verify H2 ring identities directly on omega = (0, 1) in F_{p^2}
    omega: Fp2 = (0, 1)
    one: Fp2 = (1, 0)
    neg_omega_m1: Fp2 = (p - 1, p - 1)
    omega_sq = fp2_mul(omega, omega, p)
    assert omega_sq == neg_omega_m1
    assert fp2_add(fp2_add(omega_sq, omega, p), one, p) == (0, 0)
    assert fp2_pow(omega, 3, p) == one
    assert fp2_pow(omega, p, p) == omega_sq
    assert fp2_pow(omega, 2 * p, p) == omega
    assert fp2_pow(omega, p * p, p) == omega

    qnr = fp2_find_nonresidue(p)
    rng = random.Random(855000 + p)

    # Sample 200 distinct deterministic random points on E_7(F_{p^2}),
    # including 180 strictly non-F_p-rational points (x in F_{p^2} \ F_p) and 20 F_p-rational points
    seen: set[Point] = set()
    pts: list[Point] = []
    non_fp_count = 0
    fp_count = 0

    while non_fp_count < 180:
        x: Fp2 = (rng.randrange(p), rng.randrange(1, p))
        rhs = fp2_add(fp2_mul(fp2_mul(x, x, p), x, p), (B_PARAM % p, 0), p)
        y = fp2_sqrt(rhs, p, qnr)
        if y is None:
            continue
        if rng.randrange(2) == 1:
            y = fp2_neg(y, p)
        P: Point = (x, y)
        if P in seen:
            continue
        seen.add(P)
        pts.append(P)
        non_fp_count += 1

    while fp_count < 20:
        x_fp = rng.randrange(p)
        x = (x_fp, 0)
        rhs = fp2_add(fp2_mul(fp2_mul(x, x, p), x, p), (B_PARAM % p, 0), p)
        y = fp2_sqrt(rhs, p, qnr)
        if y is None or y[1] != 0:
            continue
        if rng.randrange(2) == 1:
            y = fp2_neg(y, p)
        P = (x, y)
        if P in seen:
            continue
        seen.add(P)
        pts.append(P)
        fp_count += 1

    assert len(pts) == POINTS_PER_PRIME

    dihedral_ok = 0
    dihedral_alt_ok = 0
    frob_sq_neg_p_ok = 0
    psi_charpoly_ok = 0
    psi_order3_ok = 0
    order_pp1_ok = 0
    nontrivial_frob_count = 0

    for P in pts:
        assert on_curve(P, p)
        psiP = psi_map(P, p)
        psi2P = psi_map(psiP, p)
        psi3P = psi_map(psi2P, p)
        assert on_curve(psiP, p) and on_curve(psi2P, p)
        assert psi3P == P
        psi_order3_ok += 1

        # Characteristic polynomial of distortion endomorphism: psi^2(P) + psi(P) + P = O
        assert ec_add(ec_add(psi2P, psiP, p), P, p) is None
        psi_charpoly_ok += 1

        piP = frob_map(P, p)
        assert on_curve(piP, p)
        if piP != P:
            nontrivial_frob_count += 1

        # Dihedral relation 1: pi(psi(P)) == psi^2(pi(P))
        lhs_dih = frob_map(psiP, p)
        rhs_dih = psi_map(psi_map(piP, p), p)
        assert lhs_dih == rhs_dih
        dihedral_ok += 1

        # Dihedral relation 2: psi(pi(P)) == pi(psi^2(P))
        assert psi_map(piP, p) == frob_map(psi2P, p)
        dihedral_alt_ok += 1

        # Frobenius-squared endomorphism: pi^2(P) == [-p]P (via UNREDUCED scalar mul)
        pi2P = frob_map(piP, p)
        neg_p_P = ec_scalar_mul_unreduced(-p, P, p)
        assert pi2P == neg_p_P
        frob_sq_neg_p_ok += 1

        # Exact unreduced group exponent check: [p + 1]P == O
        assert ec_scalar_mul_unreduced(p + 1, P, p) is None
        order_pp1_ok += 1

    tag = f"p{p}"
    return {
        f"{tag}_p": p,
        f"{tag}_m": m,
        f"{tag}_poly_roots_in_Fp": roots_poly,
        f"{tag}_omega_H2_ok": 1,
        f"{tag}_points_tested": len(pts),
        f"{tag}_non_Fp_points": non_fp_count,
        f"{tag}_Fp_points": fp_count,
        f"{tag}_nontrivial_frob_points": nontrivial_frob_count,
        f"{tag}_dihedral_pi_psi_ok": dihedral_ok,
        f"{tag}_dihedral_psi_pi_ok": dihedral_alt_ok,
        f"{tag}_frob_sq_eq_neg_p_ok": frob_sq_neg_p_ok,
        f"{tag}_psi_charpoly_ok": psi_charpoly_ok,
        f"{tag}_psi_order3_ok": psi_order3_ok,
        f"{tag}_unreduced_pp1_O_ok": order_pp1_ok,
    }


def main() -> None:
    t0 = time.perf_counter()
    res: dict[str, int] = {
        "b_param": B_PARAM,
        "primes_tested": len(PRIMES),
    }
    total_pts = 0
    total_dih = 0
    total_frob2 = 0
    for p in PRIMES:
        sub = verify_prime(p)
        res.update(sub)
        total_pts += sub[f"p{p}_points_tested"]
        total_dih += sub[f"p{p}_dihedral_pi_psi_ok"]
        total_frob2 += sub[f"p{p}_frob_sq_eq_neg_p_ok"]

    res["total_points_tested"] = total_pts
    res["total_dihedral_ok"] = total_dih
    res["total_frob_sq_neg_p_ok"] = total_frob2
    res["violations"] = 0

    elapsed = time.perf_counter() - t0
    print(
        f"Verified E_7(F_{{p^2}}) Frobenius-distortion dihedral algebra across p in {PRIMES}: "
        f"{total_pts} points ({total_dih}/{total_pts} pi(psi)=psi^2(pi), "
        f"{total_frob2}/{total_pts} pi^2=[-p]), 0 violations in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
