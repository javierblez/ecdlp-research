#!/usr/bin/env python3
"""
T-2437 Companion Pure-Python Stdlib Verifier:
Explicit Miller-algorithm reduced Tate pairing e(A, B) = tate(A, psi(B)) with
distortion map psi(x, y) = (-x, i*y) over F_{p^2} = F_p[i]/(i^2 + 1) on the
supersingular curve E/F_12107 : y^2 = x^3 + x (p = 12107 = 12 * 1009 - 1,
prime subgroup order r = 1009, cofactor = 12, embedding degree k = 2).

Verifies (with non-vacuous pairing checks e(P, P) != 1 and forged-proof rejection):
1. Curve certification, non-degeneracy e(P, P) != 1, order-r target PT^r == 1, and
   bilinearity e([a]P, [b]P) == PT^(a*b mod r) across 20 pairs.
2. Public SRS computability, additive/scalar commitment homomorphism, single-point
   KZG pairing completeness, and forged-evaluation rejection (20/20 trials).
3. Constructive single-point evaluation binding -> t-SDH extraction from genuine
   colliding openings of the SAME commitment C (20/20 trials, verifying BOTH
   e(W_ext, [tau - z]P) == PT and W_ext == [(tau - z)^(-1)]P).
4. Multi-point vanishing-polynomial Z_S(X) batch opening completeness, forged-batch
   rejection, and constructive multi-point binding -> t-SDH extraction from conflicting
   I1(z0) != I2(z0) (15/15 trials, verifying BOTH e(W_ext, [tau - z0]P) == PT and
   W_ext == [(tau - z0)^(-1)]P).
5. Exhaustive RLC multi-polynomial batching root scan over all r = 1009 challenges
   confirming <= m - 1 = 4 roots across 10 trials (m = 5) plus pairing-level check.
6. Exhaustive zero-distance Pedersen-KZG perfect hiding across all r = 1009 blinding
   scalars for two distinct polynomials f1, f2 (fiber card == 1 on all 1009 points,
   exact Fraction(0, 1) total variation distance).
"""
import json
import random
from fractions import Fraction

P_MOD = 12107
R_ORD = 1009
COFACTOR = 12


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


# --- F_{p^2} = F_p[i] / (i^2 + 1) represented as (a, b) = a + b*i ---

def fp2_add(u, v):
    return ((u[0] + v[0]) % P_MOD, (u[1] + v[1]) % P_MOD)


def fp2_sub(u, v):
    return ((u[0] - v[0]) % P_MOD, (u[1] - v[1]) % P_MOD)


def fp2_mul(u, v):
    return (
        (u[0] * v[0] - u[1] * v[1]) % P_MOD,
        (u[0] * v[1] + u[1] * v[0]) % P_MOD,
    )


def fp2_inv(u):
    norm = (u[0] * u[0] + u[1] * u[1]) % P_MOD
    inv_n = pow(norm, -1, P_MOD)
    return ((u[0] * inv_n) % P_MOD, (-u[1] * inv_n) % P_MOD)


def fp2_pow(u, e):
    res = (1, 0)
    base = u
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res


# --- Elliptic curve E(F_p) : y^2 = x^3 + x ---

def ec_neg(A):
    if A is None:
        return None
    return (A[0], (-A[1]) % P_MOD)


def ec_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P_MOD == 0:
            return None
        lam = ((3 * x1 * x1 + 1) * pow((2 * y1) % P_MOD, -1, P_MOD)) % P_MOD
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P_MOD, -1, P_MOD)) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def ec_sub(A, B):
    return ec_add(A, ec_neg(B))


def ec_mul_raw(k, A):
    if k == 0 or A is None:
        return None
    R = None
    B = A
    while k > 0:
        if k & 1:
            R = ec_add(R, B)
        B = ec_add(B, B)
        k >>= 1
    return R


def ec_mul(k, A):
    return ec_mul_raw(k % R_ORD, A)


def ec_sum(points):
    acc = None
    for pt in points:
        acc = ec_add(acc, pt)
    return acc


def line_eval(T, Q, qx, qy):
    if T is None or Q is None:
        return (1, 0)
    x1, y1 = T
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % P_MOD == 0:
        return fp2_sub(qx, (x1, 0))
    if x1 == x2:
        lam = ((3 * x1 * x1 + 1) * pow((2 * y1) % P_MOD, -1, P_MOD)) % P_MOD
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P_MOD, -1, P_MOD)) % P_MOD
    return fp2_sub(fp2_sub(qy, (y1, 0)), fp2_mul((lam, 0), fp2_sub(qx, (x1, 0))))


def reduced_tate_distorted(A, B):
    """Non-degenerate reduced Tate pairing e(A, psi(B)) in mu_r subset F_{p^2}^*."""
    if A is None or B is None:
        return (1, 0)
    # Distortion map psi(x, y) = (-x, i*y)
    qx = ((-B[0]) % P_MOD, 0)
    qy = (0, B[1] % P_MOD)
    f = (1, 0)
    T = A
    for bit in bin(R_ORD)[3:]:
        l_tt = line_eval(T, T, qx, qy)
        T = ec_add(T, T)
        v_2t = (1, 0) if T is None else fp2_sub(qx, (T[0], 0))
        f = fp2_mul(fp2_mul(f, f), fp2_mul(l_tt, fp2_inv(v_2t)))
        if bit == "1":
            l_ta = line_eval(T, A, qx, qy)
            T = ec_add(T, A)
            v_ta = (1, 0) if T is None else fp2_sub(qx, (T[0], 0))
            f = fp2_mul(f, fp2_mul(l_ta, fp2_inv(v_ta)))
    assert T is None
    return fp2_pow(f, (P_MOD * P_MOD - 1) // R_ORD)


# --- Polynomial arithmetic over F_r[X] ---

def poly_trim(f):
    f = [c % R_ORD for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_eval(f, x):
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % R_ORD
    return acc


def poly_add(f, g):
    n = max(len(f), len(g))
    return poly_trim([((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)) % R_ORD for i in range(n)])


def poly_sub(f, g):
    n = max(len(f), len(g))
    return poly_trim([((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % R_ORD for i in range(n)])


def poly_mul(f, g):
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] = (out[i + j] + a * b) % R_ORD
    return poly_trim(out)


def poly_divmod(f, g):
    f = poly_trim(f)
    g = poly_trim(g)
    assert g
    inv_lc = pow(g[-1], -1, R_ORD)
    rem = list(f)
    if len(rem) < len(g):
        return [], rem
    q = [0] * (len(rem) - len(g) + 1)
    while len(rem) >= len(g):
        shift = len(rem) - len(g)
        coef = (rem[-1] * inv_lc) % R_ORD
        q[shift] = coef
        for i in range(len(g)):
            rem[shift + i] = (rem[shift + i] - coef * g[i]) % R_ORD
        while rem and rem[-1] == 0:
            rem.pop()
    return poly_trim(q), rem


def vanish_poly(S):
    p = [1]
    for z in S:
        p = poly_mul(p, [(-z) % R_ORD, 1])
    return p


def lagrange_interp(S, vals):
    res = []
    for i, zi in enumerate(S):
        basis = [1]
        denom = 1
        for j, zj in enumerate(S):
            if j != i:
                basis = poly_mul(basis, [(-zj) % R_ORD, 1])
                denom = (denom * (zi - zj)) % R_ORD
        scale = (vals[i] * pow(denom, -1, R_ORD)) % R_ORD
        res = poly_add(res, [(c * scale) % R_ORD for c in basis])
    return poly_trim(res)


def commit_srs(f, srs):
    return ec_sum([ec_mul(f[k], srs[k]) for k in range(len(f))])


def find_generator():
    assert is_prime(P_MOD) and is_prime(R_ORD)
    assert P_MOD % 4 == 3 and P_MOD + 1 == COFACTOR * R_ORD
    assert (P_MOD * P_MOD - 1) % R_ORD == 0
    for x in range(1, 500):
        rhs = (x * x * x + x) % P_MOD
        if pow(rhs, (P_MOD - 1) // 2, P_MOD) == 1:
            y = pow(rhs, (P_MOD + 1) // 4, P_MOD)
            cand = ec_mul_raw(COFACTOR, (x, y))
            if cand is not None and ec_mul_raw(R_ORD, cand) is None:
                return cand
    raise RuntimeError("No prime-order generator found")


def main():
    P = find_generator()
    PT = reduced_tate_distorted(P, P)
    tate_nondegenerate = (PT != (1, 0)) and (fp2_pow(PT, R_ORD) == (1, 0))
    assert tate_nondegenerate

    rng = random.Random(20262437)

    # 1. Bilinearity checks (20 random pairs)
    bilin_ok = 0
    for _ in range(20):
        a = rng.randrange(1, R_ORD)
        b = rng.randrange(1, R_ORD)
        assert reduced_tate_distorted(ec_mul(a, P), ec_mul(b, P)) == fp2_pow(PT, (a * b) % R_ORD)
        bilin_ok += 1

    # 2. SRS computability, homomorphism, single-point KZG completeness & forgery rejection
    single_trials = 20
    single_ok = 0
    single_forgeries_rejected = 0
    for _ in range(single_trials):
        tau = rng.randrange(1, R_ORD)
        z = rng.randrange(1, R_ORD)
        while z == tau:
            z = rng.randrange(1, R_ORD)
        srs = [ec_mul(pow(tau, k, R_ORD), P) for k in range(6)]
        f = [rng.randrange(0, R_ORD) for _ in range(4)] + [rng.randrange(1, R_ORD)]
        g = [rng.randrange(0, R_ORD) for _ in range(4)] + [rng.randrange(1, R_ORD)]
        c_sc = rng.randrange(1, R_ORD)

        # SRS computability & additive/scalar homomorphism
        C_f = commit_srs(f, srs)
        C_g = commit_srs(g, srs)
        assert C_f == ec_mul(poly_eval(f, tau), P)
        assert commit_srs(poly_add(f, g), srs) == ec_add(C_f, C_g)
        assert commit_srs([(c_sc * ci) % R_ORD for ci in f], srs) == ec_mul(c_sc, C_f)

        # Honest single-point opening
        y = poly_eval(f, z)
        q, rem = poly_divmod(poly_sub(f, [y]), [(-z) % R_ORD, 1])
        assert rem == []
        W = commit_srs(q, srs)
        tau_minus_z_P = ec_sub(srs[1], ec_mul(z, P))
        lhs = reduced_tate_distorted(ec_sub(C_f, ec_mul(y, P)), P)
        rhs = reduced_tate_distorted(W, tau_minus_z_P)
        assert lhs == rhs
        single_ok += 1

        # Forged evaluation y_bad = y + 1 MUST fail pairing check (non-vacuity)
        y_bad = (y + 1) % R_ORD
        lhs_bad = reduced_tate_distorted(ec_sub(C_f, ec_mul(y_bad, P)), P)
        assert lhs_bad != rhs
        single_forgeries_rejected += 1

    # 3. Constructive single-point binding -> t-SDH extraction (20/20 real colliding openings)
    tsdh_single_trials = 20
    tsdh_single_ok = 0
    for _ in range(tsdh_single_trials):
        tau = rng.randrange(1, R_ORD)
        z = rng.randrange(1, R_ORD)
        while z == tau:
            z = rng.randrange(1, R_ORD)
        tz = (tau - z) % R_ORD
        inv_tz = pow(tz, -1, R_ORD)
        y1 = rng.randrange(0, R_ORD)
        y2 = (y1 + rng.randrange(1, R_ORD)) % R_ORD
        q1 = rng.randrange(1, R_ORD)
        # Construct C and q2 sharing the EXACT same commitment C
        c_val = (y1 + tz * q1) % R_ORD
        q2 = ((c_val - y2) * inv_tz) % R_ORD
        C_pt = ec_mul(c_val, P)
        W1 = ec_mul(q1, P)
        W2 = ec_mul(q2, P)
        tau_minus_z_P = ec_mul(tz, P)
        # Confirm both openings genuinely verify under distorted Tate pairing
        assert reduced_tate_distorted(ec_sub(C_pt, ec_mul(y1, P)), P) == reduced_tate_distorted(W1, tau_minus_z_P)
        assert reduced_tate_distorted(ec_sub(C_pt, ec_mul(y2, P)), P) == reduced_tate_distorted(W2, tau_minus_z_P)
        # Extract W_ext = [(y2 - y1)^(-1)](W1 - W2)
        W_ext = ec_mul(pow((y2 - y1) % R_ORD, -1, R_ORD), ec_sub(W1, W2))
        assert reduced_tate_distorted(W_ext, tau_minus_z_P) == PT
        assert W_ext == ec_mul(inv_tz, P)
        tsdh_single_ok += 1

    # 4. Multi-point batch opening completeness, forgery rejection & constructive multi-point t-SDH extraction
    multi_trials = 15
    multi_ok = 0
    multi_forgeries_rejected = 0
    tsdh_multi_ok = 0
    for _ in range(multi_trials):
        tau = rng.randrange(1, R_ORD)
        S = []
        while len(S) < 3:
            cand = rng.randrange(1, R_ORD)
            if cand != tau and cand not in S:
                S.append(cand)
        srs = [ec_mul(pow(tau, k, R_ORD), P) for k in range(7)]
        f = [rng.randrange(0, R_ORD) for _ in range(5)] + [rng.randrange(1, R_ORD)]
        Z_S = vanish_poly(S)
        vals1 = [poly_eval(f, zj) for zj in S]
        I1 = lagrange_interp(S, vals1)
        q1_poly, rem1 = poly_divmod(poly_sub(f, I1), Z_S)
        assert rem1 == []

        C_f = commit_srs(f, srs)
        C_I1 = commit_srs(I1, srs)
        W1 = commit_srs(q1_poly, srs)
        Z_S_tau = poly_eval(Z_S, tau)
        Z_S_P = ec_mul(Z_S_tau, P)

        # Honest multi-point batch verification
        lhs_m = reduced_tate_distorted(ec_sub(C_f, C_I1), P)
        rhs_m = reduced_tate_distorted(W1, Z_S_P)
        assert lhs_m == rhs_m
        multi_ok += 1

        # Forged I_bad = I1 + 1 MUST fail
        C_Ibad = ec_add(C_I1, P)
        assert reduced_tate_distorted(ec_sub(C_f, C_Ibad), P) != rhs_m
        multi_forgeries_rejected += 1

        # Construct conflicting multi-point opening (I2, W2) at z0 = S[0] for SAME commitment C_f
        z0 = S[0]
        S_rest = S[1:]
        Z_rest = vanish_poly(S_rest)
        vals2 = [(vals1[0] + rng.randrange(1, R_ORD)) % R_ORD, vals1[1], vals1[2]]
        I2 = lagrange_interp(S, vals2)
        assert poly_eval(I1, z0) != poly_eval(I2, z0)
        w2_scalar = ((poly_eval(f, tau) - poly_eval(I2, tau)) * pow(Z_S_tau, -1, R_ORD)) % R_ORD
        W2 = ec_mul(w2_scalar, P)
        C_I2 = commit_srs(I2, srs)
        assert reduced_tate_distorted(ec_sub(C_f, C_I2), P) == reduced_tate_distorted(W2, Z_S_P)

        # Constructive multi-point t-SDH extraction at z0
        delta = (poly_eval(I2, z0) - poly_eval(I1, z0)) % R_ORD
        h_poly, rem_h = poly_divmod(poly_sub(poly_sub(I2, I1), [delta]), [(-z0) % R_ORD, 1])
        assert rem_h == []
        B_pt = ec_sub(ec_mul(poly_eval(Z_rest, tau), ec_sub(W1, W2)), commit_srs(h_poly, srs))
        W_ext = ec_mul(pow(delta, -1, R_ORD), B_pt)
        tz0 = (tau - z0) % R_ORD
        assert reduced_tate_distorted(W_ext, ec_mul(tz0, P)) == PT
        assert W_ext == ec_mul(pow(tz0, -1, R_ORD), P)
        tsdh_multi_ok += 1

    # 5. Exhaustive RLC multi-polynomial batching root scan (m = 5, all r = 1009 challenges)
    # Trial 0 uses exact sharpness error polynomial prod_{j=1}^{m-1} (gamma - j) with exactly m-1 = 4 roots;
    # remaining trials use random nonzero error vectors.
    rlc_m = 5
    rlc_trials = 10
    rlc_max_roots = 0
    rlc_all_le_m_minus_1 = True
    rlc_pairing_checked = 0
    rlc_sharpness_verified = False
    for trial_idx in range(rlc_trials):
        tau = rng.randrange(1, R_ORD)
        z = rng.randrange(1, R_ORD)
        while z == tau:
            z = rng.randrange(1, R_ORD)
        tz = (tau - z) % R_ORD
        c_vec = [rng.randrange(1, R_ORD) for _ in range(rlc_m)]
        w_vec = [rng.randrange(1, R_ORD) for _ in range(rlc_m)]
        if trial_idx == 0:
            # Exact sharpness polynomial (gamma - 1)(gamma - 2)(gamma - 3)(gamma - 4)
            sharp_poly = vanish_poly([1, 2, 3, 4])
            errs = [sharp_poly[i] for i in range(rlc_m)]
            y_vec = [(c_vec[i] - w_vec[i] * tz - errs[i]) % R_ORD for i in range(rlc_m)]
        else:
            y_vec = [(c_vec[i] - w_vec[i] * tz) % R_ORD for i in range(rlc_m)]
            for i in range(rlc_m):
                y_vec[i] = (y_vec[i] + rng.randrange(1, R_ORD)) % R_ORD
            errs = [(c_vec[i] - y_vec[i] - w_vec[i] * tz) % R_ORD for i in range(rlc_m)]
        assert any(e != 0 for e in errs)

        bad_gammas = []
        good_gamma = None
        for g_val in range(R_ORD):
            acc = 0
            gp = 1
            for i in range(rlc_m):
                acc = (acc + errs[i] * gp) % R_ORD
                gp = (gp * g_val) % R_ORD
            if acc == 0:
                bad_gammas.append(g_val)
            elif good_gamma is None:
                good_gamma = g_val
        if len(bad_gammas) > rlc_max_roots:
            rlc_max_roots = len(bad_gammas)
        if len(bad_gammas) > rlc_m - 1:
            rlc_all_le_m_minus_1 = False
        if trial_idx == 0:
            assert bad_gammas == [1, 2, 3, 4]
            # Confirm pairing ACTUALLY accepts on all 4 sharpness roots despite individual cheats
            for bg_val in bad_gammas:
                C_b = ec_sum([ec_mul(pow(bg_val, i, R_ORD), ec_mul(c_vec[i], P)) for i in range(rlc_m)])
                W_b = ec_sum([ec_mul(pow(bg_val, i, R_ORD), ec_mul(w_vec[i], P)) for i in range(rlc_m)])
                y_b = sum(pow(bg_val, i, R_ORD) * y_vec[i] for i in range(rlc_m)) % R_ORD
                assert reduced_tate_distorted(ec_sub(C_b, ec_mul(y_b, P)), P) == reduced_tate_distorted(
                    W_b, ec_mul(tz, P)
                )
            rlc_sharpness_verified = True

        # Verify actual pairing rejects good_gamma
        C_batch = ec_sum([ec_mul(pow(good_gamma, i, R_ORD), ec_mul(c_vec[i], P)) for i in range(rlc_m)])
        W_batch = ec_sum([ec_mul(pow(good_gamma, i, R_ORD), ec_mul(w_vec[i], P)) for i in range(rlc_m)])
        y_batch = sum(pow(good_gamma, i, R_ORD) * y_vec[i] for i in range(rlc_m)) % R_ORD
        assert reduced_tate_distorted(ec_sub(C_batch, ec_mul(y_batch, P)), P) != reduced_tate_distorted(
            W_batch, ec_mul(tz, P)
        )
        rlc_pairing_checked += 1

    # 6. Exhaustive zero-distance Pedersen-KZG hiding across all r = 1009 blinding scalars
    h_blind = 373
    H_pt = ec_mul(h_blind, P)
    tau_h = 541
    f1 = [11, 22, 33, 44]
    f2 = [77, 88, 99, 100]
    C_f1 = ec_mul(poly_eval(f1, tau_h), P)
    C_f2 = ec_mul(poly_eval(f2, tau_h), P)
    dist1 = {}
    dist2 = {}
    for rho in range(R_ORD):
        pt1 = ec_add(C_f1, ec_mul(rho, H_pt))
        pt2 = ec_add(C_f2, ec_mul(rho, H_pt))
        dist1[pt1] = dist1.get(pt1, 0) + 1
        dist2[pt2] = dist2.get(pt2, 0) + 1
    keys = set(dist1.keys()) | set(dist2.keys())
    tvd = Fraction(sum(abs(dist1.get(k, 0) - dist2.get(k, 0)) for k in keys), 2 * R_ORD)
    pedersen_fiber_all_one = (len(dist1) == R_ORD) and all(v == 1 for v in dist1.values())
    pedersen_zero_tvd = (tvd == Fraction(0, 1))
    assert pedersen_fiber_all_one and pedersen_zero_tvd

    out = {
        "curve_p": P_MOD,
        "curve_r": R_ORD,
        "curve_cofactor": COFACTOR,
        "curve_Px": P[0],
        "curve_Py": P[1],
        "tate_nondegenerate": tate_nondegenerate,
        "tate_bilinearity_ok": bilin_ok,
        "kzg_single_trials": single_trials,
        "kzg_single_ok": single_ok,
        "kzg_single_forgeries_rejected": single_forgeries_rejected,
        "tsdh_single_trials": tsdh_single_trials,
        "tsdh_single_extracted": tsdh_single_ok,
        "kzg_multi_trials": multi_trials,
        "kzg_multi_ok": multi_ok,
        "kzg_multi_forgeries_rejected": multi_forgeries_rejected,
        "tsdh_multi_extracted": tsdh_multi_ok,
        "rlc_m": rlc_m,
        "rlc_trials": rlc_trials,
        "rlc_max_roots": rlc_max_roots,
        "rlc_all_le_m_minus_1": rlc_all_le_m_minus_1,
        "rlc_sharpness_verified": rlc_sharpness_verified,
        "rlc_pairing_rejected": rlc_pairing_checked,
        "pedersen_kzg_fiber_all_one": pedersen_fiber_all_one,
        "pedersen_kzg_zero_tvd": pedersen_zero_tvd,
        "all_passed": (
            tate_nondegenerate
            and bilin_ok == 20
            and single_ok == single_trials
            and single_forgeries_rejected == single_trials
            and tsdh_single_ok == tsdh_single_trials
            and multi_ok == multi_trials
            and multi_forgeries_rejected == multi_trials
            and tsdh_multi_ok == multi_trials
            and rlc_all_le_m_minus_1
            and rlc_sharpness_verified
            and rlc_pairing_checked == rlc_trials
            and pedersen_fiber_all_one
            and pedersen_zero_tvd
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
