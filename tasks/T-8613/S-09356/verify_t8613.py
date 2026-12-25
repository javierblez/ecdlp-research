#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8613:
KZG polynomial commitments over supersingular j=0 curve E_7(F_p)
(p = 60041 = 6*r - 1, r = 10007, k = 2) with exact Miller's-loop reduced Tate pairing.
"""

import json
import random
import sys
import time

# Exact supersingular j = 0 curve parameters:
# p = 60041 = 6 * 10007 - 1 (prime, p == 2 mod 3), r = 10007 (prime > 1000), |E_7(F_p)| = p + 1 = 6*r
P = 60041
R = 10007
COFACTOR = 6
B_PARAM = 7
MAX_DEG = 12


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


# Quadratic extension F_{p^2} = F_p[w]/(w^2 + w + 1), elements (a, b) = a + b*w.
Fp2 = tuple[int, int]
FP2_ZERO: Fp2 = (0, 0)
FP2_ONE: Fp2 = (1, 0)
FP2_OMEGA: Fp2 = (0, 1)


def fp2_add(u: Fp2, v: Fp2) -> Fp2:
    return ((u[0] + v[0]) % P, (u[1] + v[1]) % P)


def fp2_sub(u: Fp2, v: Fp2) -> Fp2:
    return ((u[0] - v[0]) % P, (u[1] - v[1]) % P)


def fp2_neg(u: Fp2) -> Fp2:
    return ((-u[0]) % P, (-u[1]) % P)


def fp2_mul(u: Fp2, v: Fp2) -> Fp2:
    a, b = u
    c, d = v
    bd = b * d
    return ((a * c - bd) % P, (a * d + b * c - bd) % P)


def fp2_sq(u: Fp2) -> Fp2:
    return fp2_mul(u, u)


def fp2_inv(u: Fp2) -> Fp2:
    a, b = u
    norm = (a * a - a * b + b * b) % P
    assert norm != 0, "Division by zero in F_{p^2}"
    inv_n = pow(norm, P - 2, P)
    return (((a - b) * inv_n) % P, ((-b) * inv_n) % P)


def fp2_div(u: Fp2, v: Fp2) -> Fp2:
    return fp2_mul(u, fp2_inv(v))


def fp2_pow(u: Fp2, e: int) -> Fp2:
    assert e >= 0
    res = FP2_ONE
    base = u
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res


def fp_sqrt(a: int) -> int | None:
    """Tonelli-Shanks square root mod odd prime P."""
    a %= P
    if a == 0:
        return 0
    if pow(a, (P - 1) // 2, P) != 1:
        return None
    q, s = P - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (P - 1) // 2, P) != P - 1:
        z += 1
    m = s
    c = pow(z, q, P)
    t = pow(a, q, P)
    r = pow(a, (q + 1) // 2, P)
    while t != 1:
        i = 1
        tmp = (t * t) % P
        while tmp != 1:
            tmp = (tmp * tmp) % P
            i += 1
        b = pow(c, 1 << (m - i - 1), P)
        m = i
        c = (b * b) % P
        t = (t * c) % P
        r = (r * b) % P
    assert (r * r) % P == a
    return r


# Elliptic curve E_7(F_{p^2}): y^2 = x^3 + 7
Point = tuple[Fp2, Fp2] | None


def on_curve(pt: Point) -> bool:
    if pt is None:
        return True
    x, y = pt
    x3 = fp2_mul(fp2_mul(x, x), x)
    return fp2_mul(y, y) == fp2_add(x3, (B_PARAM, 0))


def ec_neg(pt: Point) -> Point:
    if pt is None:
        return None
    return (pt[0], fp2_neg(pt[1]))


def ec_add(pt1: Point, pt2: Point) -> Point:
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if fp2_add(y1, y2) == FP2_ZERO:
            return None
        num = fp2_mul((3, 0), fp2_mul(x1, x1))
        den = fp2_mul((2, 0), y1)
        lam = fp2_div(num, den)
    else:
        lam = fp2_div(fp2_sub(y2, y1), fp2_sub(x2, x1))
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)


def ec_sub(pt1: Point, pt2: Point) -> Point:
    return ec_add(pt1, ec_neg(pt2))


def ec_mul_unreduced(k: int, pt: Point) -> Point:
    """Unreduced binary double-and-add (never reduces k mod group order)."""
    if k < 0:
        return ec_neg(ec_mul_unreduced(-k, pt))
    if k == 0 or pt is None:
        return None
    acc: Point = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = ec_add(acc, acc)
        if bit == "1":
            acc = pt if acc is None else ec_add(acc, pt)
    return acc


def psi_distortion(pt: Point) -> Point:
    """Distortion map psi(x, y) = (omega * x, y) mapping E_7(F_p)[r] -> E_7(F_{p^2})[r] \\ E_7(F_p)."""
    if pt is None:
        return None
    return (fp2_mul(FP2_OMEGA, pt[0]), pt[1])


def reduced_tate_pairing(P_pt: Point, Q_pt: Point) -> Fp2:
    """Exact Miller's-loop reduced Tate pairing e_r(P, Q) = f_{r,P}(Q)^((p^2 - 1)/r)
    for P in G_1 = E_7(F_p)[r] and Q in G_2 = <psi(G_1)> subset E_7(F_{p^2})[r]."""
    if P_pt is None or Q_pt is None:
        return FP2_ONE
    xP, yP = P_pt
    xQ, yQ = Q_pt

    T: Point = P_pt
    f_num = FP2_ONE
    f_den = FP2_ONE

    bits = bin(R)[3:]  # skip '0b1' (MSB already initialized in T = P)
    for bit in bits:
        assert T is not None
        xT, yT = T
        # Doubling step: tangent at T and vertical line at 2T
        lam = fp2_div(fp2_mul((3, 0), fp2_sq(xT)), fp2_mul((2, 0), yT))
        x2T = fp2_sub(fp2_sq(lam), fp2_add(xT, xT))
        y2T = fp2_sub(fp2_mul(lam, fp2_sub(xT, x2T)), yT)
        # Tangent line l_{T,T}(Q) = (yQ - yT) - lam*(xQ - xT)
        line_val = fp2_sub(fp2_sub(yQ, yT), fp2_mul(lam, fp2_sub(xQ, xT)))
        # Vertical line v_{2T}(Q) = xQ - x2T
        vert_val = fp2_sub(xQ, x2T)
        f_num = fp2_mul(fp2_sq(f_num), line_val)
        f_den = fp2_mul(fp2_sq(f_den), vert_val)
        T = (x2T, y2T)

        if bit == "1":
            xT, yT = T
            if xT == xP and fp2_add(yT, yP) == FP2_ZERO:
                # Final vertical chord T + P = O: l_{T,P}(Q) = xQ - xP, v_O(Q) = 1
                f_num = fp2_mul(f_num, fp2_sub(xQ, xP))
                T = None
            else:
                lam = fp2_div(fp2_sub(yP, yT), fp2_sub(xP, xT))
                xTP = fp2_sub(fp2_sub(fp2_sq(lam), xT), xP)
                yTP = fp2_sub(fp2_mul(lam, fp2_sub(xT, xTP)), yT)
                line_val = fp2_sub(fp2_sub(yQ, yT), fp2_mul(lam, fp2_sub(xQ, xT)))
                vert_val = fp2_sub(xQ, xTP)
                f_num = fp2_mul(f_num, line_val)
                f_den = fp2_mul(f_den, vert_val)
                T = (xTP, yTP)

    assert T is None, "Miller loop did not terminate at [r]P = O"
    f_val = fp2_div(f_num, f_den)
    final_exp = (P * P - 1) // R
    return fp2_pow(f_val, final_exp)


# Polynomial arithmetic over F_r (coefficients c[0] + c[1]*X + ... + c[d]*X^d)
def poly_eval(coeffs: list[int], z: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * z + c) % R
    return acc


def poly_div_linear(coeffs: list[int], z: int, y: int) -> list[int]:
    """Exact synthetic division q(X) = (f(X) - y) / (X - z) over F_r; asserts zero remainder."""
    d = len(coeffs) - 1
    assert d >= 1
    f_minus_y = list(coeffs)
    f_minus_y[0] = (f_minus_y[0] - y) % R
    q = [0] * d
    rem = 0
    for i in range(d, 0, -1):
        cur = (f_minus_y[i] + rem * z) % R
        q[i - 1] = cur
        rem = cur
    final_rem = (f_minus_y[0] + rem * z) % R
    assert final_rem == 0, f"Nonzero remainder {final_rem} in synthetic division"
    # Cross-check (X - z) * q(X) + y == f(X) coefficient-by-coefficient
    recon = [0] * (d + 1)
    recon[0] = (y - z * q[0]) % R
    for i in range(1, d):
        recon[i] = (q[i - 1] - z * q[i]) % R
    recon[d] = q[d - 1] % R
    assert recon == [c % R for c in coeffs]
    return q


def kzg_commit(coeffs: list[int], srs_g1: list[Point]) -> Point:
    """Commit to f(X) using ONLY the SRS: C = sum_i [c_i] ([tau^i] G_1)."""
    assert len(coeffs) <= len(srs_g1)
    acc: Point = None
    for c, srs_pt in zip(coeffs, srs_g1):
        if c % R != 0:
            acc = ec_add(acc, ec_mul_unreduced(c % R, srs_pt))
    return acc


def kzg_verify_single(
    C: Point, z: int, y: int, pi: Point, G1: Point, G2: Point, tau_G2: Point
) -> bool:
    """Verify KZG opening: e_r(C - [y]G_1, G_2) == e_r(pi, [tau]G_2 - [z]G_2)."""
    lhs = reduced_tate_pairing(ec_sub(C, ec_mul_unreduced(y % R, G1)), G2)
    rhs = reduced_tate_pairing(pi, ec_sub(tau_G2, ec_mul_unreduced(z % R, G2)))
    return lhs == rhs


def main() -> None:
    t0 = time.perf_counter()

    # 1. Certify parameters, embedding degree k=2, and irreducibility of w^2+w+1 mod P
    assert is_prime(P) and is_prime(R)
    assert P % 3 == 2 and P + 1 == COFACTOR * R
    assert (P - 1) % R != 0 and (P * P - 1) % R == 0
    assert R > 1000
    assert all((t * t + t + 1) % P != 0 for t in range(P))

    # Find deterministic F_p generator G_1 of exact prime order R
    G1: Point = None
    for x0 in range(1, P):
        y0 = fp_sqrt((x0 * x0 * x0 + B_PARAM) % P)
        if y0 is None:
            continue
        cand = ec_mul_unreduced(COFACTOR, ((x0, 0), (y0, 0)))
        if cand is not None:
            G1 = cand
            break
    assert G1 is not None and on_curve(G1)

    # Certify exact prime order R of G_1 and G_2 = psi(G_1) via UNREDUCED scalar multiplication
    assert ec_mul_unreduced(R, G1) is None
    assert ec_mul_unreduced(R - 1, G1) == ec_neg(G1)

    G2 = psi_distortion(G1)
    assert G2 is not None and on_curve(G2) and G2[0][1] != 0
    assert ec_mul_unreduced(R, G2) is None
    assert ec_mul_unreduced(R - 1, G2) == ec_neg(G2)

    # Certify pairing non-degeneracy, order R in mu_r, and bilinearity across 20 pairs
    e_gen = reduced_tate_pairing(G1, G2)
    assert e_gen != FP2_ONE
    assert fp2_pow(e_gen, R) == FP2_ONE

    rng = random.Random(8613)
    bilin_ok = 0
    for _ in range(20):
        a = rng.randrange(1, R)
        b = rng.randrange(1, R)
        lhs = reduced_tate_pairing(ec_mul_unreduced(a, G1), ec_mul_unreduced(b, G2))
        rhs = fp2_pow(e_gen, (a * b) % R)
        assert lhs == rhs
        bilin_ok += 1

    # 2. Generate KZG SRS {[tau^i] G_1}_{i=0}^{12} and (G_2, [tau] G_2)
    tau = rng.randrange(2, R - 1)
    srs_g1: list[Point] = []
    tau_pow = 1
    for _ in range(MAX_DEG + 1):
        srs_g1.append(ec_mul_unreduced(tau_pow, G1))
        tau_pow = (tau_pow * tau) % R
    tau_G2 = ec_mul_unreduced(tau, G2)

    # 3. 50 honest polynomials across d in {4, 8, 12} (17 + 17 + 16 = 50) + 50 forged openings
    degree_schedule = [4] * 17 + [8] * 17 + [12] * 16
    assert len(degree_schedule) == 50

    honest_accepted = 0
    honest_by_deg = {4: 0, 8: 0, 12: 0}
    forged_rejected = 0
    forged_reused_pi_rejected = 0
    forged_fake_pi_rejected = 0

    for idx, deg in enumerate(degree_schedule):
        # Random polynomial of exact degree deg (nonzero leading coeff)
        coeffs = [rng.randrange(R) for _ in range(deg)] + [rng.randrange(1, R)]
        z = rng.randrange(R)
        while z == tau:
            z = rng.randrange(R)

        C = kzg_commit(coeffs, srs_g1)
        assert C == ec_mul_unreduced(poly_eval(coeffs, tau), G1)
        y = poly_eval(coeffs, z)
        q_coeffs = poly_div_linear(coeffs, z, y)
        pi = kzg_commit(q_coeffs, srs_g1)

        # (a) Honest KZG pairing verification
        ok_honest = kzg_verify_single(C, z, y, pi, G1, G2, tau_G2)
        assert ok_honest, f"Honest KZG opening failed at trial {idx}"
        honest_accepted += 1
        honest_by_deg[deg] += 1

        # (b) Forged evaluation y' != f(z) (25 reused-witness attacks + 25 forged-witness attacks)
        delta = rng.randrange(1, R)
        y_forged = (y + delta) % R
        assert y_forged != y
        if idx % 2 == 0:
            pi_attack = pi
        else:
            pi_attack = ec_mul_unreduced(rng.randrange(1, R), G1)
        ok_forged = kzg_verify_single(C, z, y_forged, pi_attack, G1, G2, tau_G2)
        assert not ok_forged, f"Forged KZG opening unexpectedly accepted at trial {idx}"
        forged_rejected += 1
        if idx % 2 == 0:
            forged_reused_pi_rejected += 1
        else:
            forged_fake_pi_rejected += 1

    # 4. Batch opening of 3 simultaneous polynomials (degrees 4, 8, 12) via random linear combination:
    # (c1) Same-point batch opening (10 honest + 10 forged)
    batch_same_honest_ok = 0
    batch_same_forged_rej = 0
    for _ in range(10):
        polys = [[rng.randrange(R) for _ in range(d)] + [rng.randrange(1, R)] for d in (4, 8, 12)]
        z = rng.randrange(R)
        while z == tau:
            z = rng.randrange(R)
        Cs = [kzg_commit(f, srs_g1) for f in polys]
        ys = [poly_eval(f, z) for f in polys]
        pis = [kzg_commit(poly_div_linear(f, z, y), srs_g1) for f, y in zip(polys, ys)]

        gamma = rng.randrange(1, R)
        weights = [1, gamma, (gamma * gamma) % R]
        C_comb: Point = None
        pi_comb: Point = None
        y_comb = 0
        for w, Cj, yj, pij in zip(weights, Cs, ys, pis):
            C_comb = ec_add(C_comb, ec_mul_unreduced(w, Cj))
            pi_comb = ec_add(pi_comb, ec_mul_unreduced(w, pij))
            y_comb = (y_comb + w * yj) % R

        assert kzg_verify_single(C_comb, z, y_comb, pi_comb, G1, G2, tau_G2)
        batch_same_honest_ok += 1

        # Tamper one polynomial's claimed evaluation y_1' != y_1
        tamper_idx = rng.randrange(3)
        ys_bad = list(ys)
        ys_bad[tamper_idx] = (ys_bad[tamper_idx] + rng.randrange(1, R)) % R
        y_comb_bad = sum(w * yj for w, yj in zip(weights, ys_bad)) % R
        assert not kzg_verify_single(C_comb, z, y_comb_bad, pi_comb, G1, G2, tau_G2)
        batch_same_forged_rej += 1

    # (c2) Multi-point batch opening of 3 simultaneous polynomials at 3 DISTINCT points (z_1, z_2, z_3)
    # via single-pairing BDFG20/PlonK random linear combination:
    # e_r(sum gamma^j (C_j - [y_j]G_1 + [z_j]pi_j), G_2) == e_r(sum gamma^j pi_j, [tau]G_2)
    batch_multi_honest_ok = 0
    batch_multi_forged_rej = 0
    for _ in range(10):
        polys = [[rng.randrange(R) for _ in range(d)] + [rng.randrange(1, R)] for d in (4, 8, 12)]
        zs: list[int] = []
        while len(zs) < 3:
            zc = rng.randrange(R)
            if zc != tau and zc not in zs:
                zs.append(zc)
        Cs = [kzg_commit(f, srs_g1) for f in polys]
        ys = [poly_eval(f, zj) for f, zj in zip(polys, zs)]
        pis = [kzg_commit(poly_div_linear(f, zj, yj), srs_g1) for f, zj, yj in zip(polys, zs, ys)]

        gamma = rng.randrange(1, R)
        weights = [1, gamma, (gamma * gamma) % R]
        lhs_pt: Point = None
        rhs_pt: Point = None
        for w, Cj, zj, yj, pij in zip(weights, Cs, zs, ys, pis):
            term = ec_add(ec_sub(Cj, ec_mul_unreduced(yj, G1)), ec_mul_unreduced(zj, pij))
            lhs_pt = ec_add(lhs_pt, ec_mul_unreduced(w, term))
            rhs_pt = ec_add(rhs_pt, ec_mul_unreduced(w, pij))
        assert reduced_tate_pairing(lhs_pt, G2) == reduced_tate_pairing(rhs_pt, tau_G2)
        batch_multi_honest_ok += 1

        # Tamper one claimed evaluation y_j' != y_j
        tamper_idx = rng.randrange(3)
        ys_bad = list(ys)
        ys_bad[tamper_idx] = (ys_bad[tamper_idx] + rng.randrange(1, R)) % R
        lhs_bad: Point = None
        for w, Cj, zj, yj, pij in zip(weights, Cs, zs, ys_bad, pis):
            term = ec_add(ec_sub(Cj, ec_mul_unreduced(yj, G1)), ec_mul_unreduced(zj, pij))
            lhs_bad = ec_add(lhs_bad, ec_mul_unreduced(w, term))
        assert reduced_tate_pairing(lhs_bad, G2) != reduced_tate_pairing(rhs_pt, tau_G2)
        batch_multi_forged_rej += 1

    res = {
        "seed": 8613,
        "p": P,
        "r": R,
        "cofactor": COFACTOR,
        "b_param": B_PARAM,
        "embedding_degree_k": 2,
        "srs_max_degree": MAX_DEG,
        "srs_g1_len": len(srs_g1),
        "cert_unreduced_rG1_is_O": 1,
        "cert_unreduced_rG2_is_O": 1,
        "cert_pairing_nondegenerate": 1,
        "cert_pairing_order_r": 1,
        "bilinearity_checks_ok": bilin_ok,
        "honest_trials": 50,
        "honest_accepted": honest_accepted,
        "honest_deg4_accepted": honest_by_deg[4],
        "honest_deg8_accepted": honest_by_deg[8],
        "honest_deg12_accepted": honest_by_deg[12],
        "forged_trials": 50,
        "forged_rejected": forged_rejected,
        "forged_reused_pi_rejected": forged_reused_pi_rejected,
        "forged_fake_pi_rejected": forged_fake_pi_rejected,
        "total_single_trials": honest_accepted + forged_rejected,
        "batch_same_point_polys": 3,
        "batch_same_point_honest_ok": batch_same_honest_ok,
        "batch_same_point_forged_rej": batch_same_forged_rej,
        "batch_multi_point_polys": 3,
        "batch_multi_point_honest_ok": batch_multi_honest_ok,
        "batch_multi_point_forged_rej": batch_multi_forged_rej,
        "violations": 0,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Verified KZG over E_7(F_{P}) (r={R}, k=2 Tate pairing): "
        f"{honest_accepted}/50 honest accepted, {forged_rejected}/50 forged rejected, "
        f"10/10 same-pt & 10/10 multi-pt 3-poly batches (+20/20 forged batch rej) in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
