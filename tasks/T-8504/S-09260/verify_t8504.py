#!/usr/bin/env python3
"""
T-8504 Verifier: General Velu l-Isogenies (l in {2, 3, 5}), Tate Point-Count
Preservation, Dual Isogeny Composition phi_hat o phi = [l], and Lossless
ECDLP Transfer (pure Python stdlib, deterministic, all parameters inline).

Explicit ordinary curves (p in [1009, 5003], j != 0, 1728, full rational E[l]):
  - l = 2: p = 1009, E: y^2 = x^3 +  1*x + 3, |E| = 1060 = 2^2 * 5 * 53,   K = <(66, 0)>
  - l = 3: p = 2029, E: y^2 = x^3 +  4*x + 5, |E| = 2034 = 2 * 3^2 * 113,  K = <(784, 1190)>
  - l = 5: p = 3001, E: y^2 = x^3 + 18*x + 5, |E| = 3100 = 2^2 * 5^2 * 31, K = <(13, 1834)>
"""

import hashlib
import json
import math

CURVES = [
    {
        "ell": 2,
        "p": 1009,
        "a": 1,
        "b": 3,
        "N": 1060,
        "r": 53,
        "k_gen": (66, 0),
    },
    {
        "ell": 3,
        "p": 2029,
        "a": 4,
        "b": 5,
        "N": 2034,
        "r": 113,
        "k_gen": (784, 1190),
    },
    {
        "ell": 5,
        "p": 3001,
        "a": 18,
        "b": 5,
        "N": 3100,
        "r": 31,
        "k_gen": (13, 1834),
    },
]

HOM_PAIRS_PER_DEG = 300
ECDLP_TRIALS_PER_DEG = 30
SEED_TAG = b"T-8504-velu-dual-isogeny-v1"


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def on_curve(pt, a, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(p1, p2, a, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt, a, p):
    """Unreduced binary double-and-add (never reduces k mod N)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        k = -k
        pt = ec_neg(pt, p)
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def enumerate_points(a, b, p):
    pts = [None]
    for x in range(p):
        y = sqrt_mod((x * x * x + a * x + b) % p, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def velu_isogeny(a, b, p, kernel_nonzero):
    """
    General normalized Velu isogeny phi : E_{a,b} -> E_{A',B'} over F_p
    for any finite subgroup K = {O} U kernel_nonzero (works for l=2 and odd l).
    Uses unified short-Weierstrass formulas:
      X(P) = x + sum_{Q in K+} (v_Q / (x - x_Q) + u_Q / (x - x_Q)^2)
      Y(P) = y * (1 - sum_{Q in K+} (v_Q / (x - x_Q)^2 + 2 * u_Q / (x - x_Q)^3))
    """
    reps = []
    seen = set()
    for Q in kernel_nonzero:
        if Q in seen:
            continue
        xq, yq = Q
        if yq == 0:
            reps.append((Q, True))
            seen.add(Q)
        else:
            reps.append((Q, False))
            seen.add(Q)
            seen.add((xq, (-yq) % p))

    v_sum = 0
    w_sum = 0
    terms = []
    for (xq, yq), is_2t in reps:
        gx = (3 * xq * xq + a) % p
        if is_2t:
            vq = gx
            uq = 0
        else:
            vq = (2 * gx) % p
            uq = (4 * yq * yq) % p
        wq = (uq + xq * vq) % p
        v_sum = (v_sum + vq) % p
        w_sum = (w_sum + wq) % p
        terms.append((xq, vq, uq))

    Ap = (a - 5 * v_sum) % p
    Bp = (b - 7 * w_sum) % p
    K_set = set(kernel_nonzero) | {None}

    def phi(pt):
        if pt in K_set:
            return None
        x, y = pt
        X = x
        dX = 1
        for xq, vq, uq in terms:
            dx = (x - xq) % p
            inv = pow(dx, -1, p)
            inv2 = (inv * inv) % p
            inv3 = (inv2 * inv) % p
            X = (X + vq * inv + uq * inv2) % p
            dX = (dX - vq * inv2 - 2 * uq * inv3) % p
        Y = (y * dX) % p
        return (X, Y)

    return Ap, Bp, phi


def bsgs_small(base_pt, target_pt, order_r, a, p):
    m = math.isqrt(order_r)
    if m * m < order_r:
        m += 1
    baby = {None: 0}
    cur = None
    for j in range(1, m):
        cur = ec_add(cur, base_pt, a, p)
        if cur not in baby:
            baby[cur] = j
    stride = ec_neg(ec_mul_unreduced(m, base_pt, a, p), p)
    gamma = target_pt
    for i in range(m + 1):
        if gamma in baby:
            k = i * m + baby[gamma]
            if k < order_r:
                return k
        gamma = ec_add(gamma, stride, a, p)
    return None


def det_indices(count, upper, tag):
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        out.append(int.from_bytes(h[:8], "big") % upper)
    return out


def main():
    violations = 0
    out = {"task": "T-8504"}

    total_dual_checks = 0
    total_dual_ok = 0
    total_rev_dual_checks = 0
    total_rev_dual_ok = 0
    total_hom_checks = 0
    total_hom_ok = 0
    total_ecdlp_checks = 0
    total_ecdlp_ok = 0

    for cfg in CURVES:
        ell = cfg["ell"]
        p = cfg["p"]
        a = cfg["a"]
        b = cfg["b"]
        N_exp = cfg["N"]
        r = cfg["r"]
        k_gen = cfg["k_gen"]
        tag = f"l{ell}"

        # 1. Certify curve E(F_p)
        p_ok = is_prime(p) and (1009 <= p <= 5003)
        disc_nonzero = (4 * pow(a, 3, p) + 27 * b * b) % p != 0
        j_num = (1728 * 4 * pow(a, 3, p)) % p
        j_den = (4 * pow(a, 3, p) + 27 * b * b) % p
        j_inv = (j_num * pow(j_den, -1, p)) % p
        pts = enumerate_points(a, b, p)
        N = len(pts)
        trace = p + 1 - N
        ordinary_ok = (trace % p != 0) and (j_inv not in (0, 1728 % p))
        count_match_exp = (N == N_exp)
        r_prime_coprime = is_prime(r) and (N % r == 0) and (math.gcd(ell, r) == 1)
        for ok in (p_ok, disc_nonzero, ordinary_ok, count_match_exp, r_prime_coprime):
            if not ok:
                violations += 1

        # 2. Certify full rational E[ell] and cyclic kernel K = <k_gen>
        l_tors = [P for P in pts if P is not None and ec_mul_unreduced(ell, P, a, p) is None]
        full_l_tors_ok = (len(l_tors) == ell * ell - 1)
        K_nonzero = [ec_mul_unreduced(k, k_gen, a, p) for k in range(1, ell)]
        k_order_ok = (
            on_curve(k_gen, a, b, p)
            and (k_gen is not None)
            and (ec_mul_unreduced(ell, k_gen, a, p) is None)
            and (len(set(K_nonzero)) == ell - 1)
            and (None not in K_nonzero)
        )
        if not (full_l_tors_ok and k_order_ok):
            violations += 1

        # 3. Compute Velu isogeny phi : E -> E' = E/K
        Ap, Bp, phi = velu_isogeny(a, b, p, K_nonzero)
        pts_p = enumerate_points(Ap, Bp, p)
        N_prime = len(pts_p)
        tate_order_eq = (N_prime == N)
        if not tate_order_eq:
            violations += 1

        # Verify every point of E maps onto E' and |ker(phi)| == ell
        ker_phi_count = 0
        phi_on_codomain_ok = 0
        for P in pts:
            im = phi(P)
            if im is None:
                ker_phi_count += 1
            if on_curve(im, Ap, Bp, p):
                phi_on_codomain_ok += 1
            else:
                violations += 1
        ker_phi_ok = (ker_phi_count == ell)
        if not ker_phi_ok:
            violations += 1

        # 4. Dual isogeny phi_hat = iota o psi from K_hat = phi(E[ell]) \ {O}
        K_hat_nonzero = sorted({phi(P) for P in l_tors} - {None})
        k_hat_size_ok = (len(K_hat_nonzero) == ell - 1)
        if not k_hat_size_ok:
            violations += 1

        App, Bpp, psi = velu_isogeny(Ap, Bp, p, K_hat_nonzero)
        dual_scaling_ok = (
            App == (pow(ell, 4, p) * a) % p
            and Bpp == (pow(ell, 6, p) * b) % p
        )
        if not dual_scaling_ok:
            violations += 1

        inv_l2 = pow(ell * ell, -1, p)
        inv_l3 = pow(ell * ell * ell, -1, p)

        def phi_hat(pt_p):
            q = psi(pt_p)
            if q is None:
                return None
            return ((q[0] * inv_l2) % p, (q[1] * inv_l3) % p)

        # Verify |ker(phi_hat)| == ell across all of E'(F_p)
        ker_phi_hat_count = sum(1 for Pp in pts_p if phi_hat(Pp) is None)
        ker_phi_hat_ok = (ker_phi_hat_count == ell)
        if not ker_phi_hat_ok:
            violations += 1

        # 5. Exhaustive dual composition checks:
        #    (a) phi_hat(phi(P)) == [ell]P on 100% of E(F_p)
        #    (b) phi(phi_hat(P')) == [ell]P' on 100% of E'(F_p)
        dual_ok = 0
        for P in pts:
            total_dual_checks += 1
            lhs = phi_hat(phi(P))
            rhs = ec_mul_unreduced(ell, P, a, p)
            if lhs == rhs and on_curve(lhs, a, b, p):
                dual_ok += 1
                total_dual_ok += 1
            else:
                violations += 1

        rev_dual_ok = 0
        for Pp in pts_p:
            total_rev_dual_checks += 1
            lhs = phi(phi_hat(Pp))
            rhs = ec_mul_unreduced(ell, Pp, Ap, p)
            if lhs == rhs and on_curve(lhs, Ap, Bp, p):
                rev_dual_ok += 1
                total_rev_dual_ok += 1
            else:
                violations += 1

        # 6. Homomorphism checks on 300 deterministic pairs for phi and phi_hat
        idx_p = det_indices(HOM_PAIRS_PER_DEG, N, SEED_TAG + f"-{tag}-p".encode())
        idx_q = det_indices(HOM_PAIRS_PER_DEG, N, SEED_TAG + f"-{tag}-q".encode())
        hom_phi_ok = 0
        hom_hat_ok = 0
        for i1, i2 in zip(idx_p, idx_q):
            total_hom_checks += 1
            P, Q = pts[i1], pts[i2]
            if phi(ec_add(P, Q, a, p)) == ec_add(phi(P), phi(Q), Ap, p):
                hom_phi_ok += 1
                total_hom_ok += 1
            else:
                violations += 1
            Pp, Qp = pts_p[i1], pts_p[i2]
            if phi_hat(ec_add(Pp, Qp, Ap, p)) == ec_add(phi_hat(Pp), phi_hat(Qp), a, p):
                hom_hat_ok += 1
            else:
                violations += 1

        # 7. Lossless ECDLP transfer on prime-order-r subgroup (gcd(ell, r) = 1)
        cofac = N // r
        Gr = None
        for P in pts:
            if P is None:
                continue
            cand = ec_mul_unreduced(cofac, P, a, p)
            if cand is not None and ec_mul_unreduced(r, cand, a, p) is None:
                Gr = cand
                break
        Gr_p = phi(Gr)
        subgrp_ok = (
            Gr is not None
            and ec_mul_unreduced(r, Gr, a, p) is None
            and ec_mul_unreduced(r - 1, Gr, a, p) == ec_neg(Gr, p)
            and Gr_p is not None
            and ec_mul_unreduced(r, Gr_p, Ap, p) is None
            and ec_mul_unreduced(r - 1, Gr_p, Ap, p) == ec_neg(Gr_p, p)
        )
        if not subgrp_ok:
            violations += 1

        ks = [1 + idx for idx in det_indices(ECDLP_TRIALS_PER_DEG, r - 1, SEED_TAG + f"-{tag}-k".encode())]
        ell_inv_r = pow(ell, -1, r)
        ecdlp_ok = 0
        for k_true in ks:
            total_ecdlp_checks += 1
            Q = ec_mul_unreduced(k_true, Gr, a, p)
            Qp = phi(Q)
            # Solve DLP on codomain E' via BSGS
            k_codomain = bsgs_small(Gr_p, Qp, r, Ap, p)
            # Also map back via phi_hat and invert ell mod r
            Q_back = phi_hat(Qp)
            k_back_times_ell = bsgs_small(Gr, Q_back, r, a, p)
            k_from_back = (k_back_times_ell * ell_inv_r) % r if k_back_times_ell is not None else None
            if (
                k_codomain == k_true
                and k_from_back == k_true
                and ec_mul_unreduced(k_codomain, Gr, a, p) == Q
            ):
                ecdlp_ok += 1
                total_ecdlp_ok += 1
            else:
                violations += 1

        out[f"{tag}_p"] = p
        out[f"{tag}_a"] = a
        out[f"{tag}_b"] = b
        out[f"{tag}_Ap"] = Ap
        out[f"{tag}_Bp"] = Bp
        out[f"{tag}_j"] = j_inv
        out[f"{tag}_trace"] = trace
        out[f"{tag}_ordinary_ok"] = ordinary_ok
        out[f"{tag}_E_order"] = N
        out[f"{tag}_Eprime_order"] = N_prime
        out[f"{tag}_tate_order_eq"] = tate_order_eq
        out[f"{tag}_ker_phi_size"] = ker_phi_count
        out[f"{tag}_ker_phi_hat_size"] = ker_phi_hat_count
        out[f"{tag}_dual_scaling_ok"] = dual_scaling_ok
        out[f"{tag}_phi_on_codomain_ok"] = phi_on_codomain_ok
        out[f"{tag}_hom_phi_ok"] = hom_phi_ok
        out[f"{tag}_hom_hat_ok"] = hom_hat_ok
        out[f"{tag}_dual_comp_ok"] = dual_ok
        out[f"{tag}_rev_dual_comp_ok"] = rev_dual_ok
        out[f"{tag}_ecdlp_r"] = r
        out[f"{tag}_ecdlp_transfer_ok"] = ecdlp_ok

    out["hom_pairs_per_deg"] = HOM_PAIRS_PER_DEG
    out["ecdlp_trials_per_deg"] = ECDLP_TRIALS_PER_DEG
    out["total_hom_checks"] = total_hom_checks
    out["total_hom_ok"] = total_hom_ok
    out["total_dual_checks"] = total_dual_checks
    out["total_dual_ok"] = total_dual_ok
    out["total_rev_dual_checks"] = total_rev_dual_checks
    out["total_rev_dual_ok"] = total_rev_dual_ok
    out["total_ecdlp_checks"] = total_ecdlp_checks
    out["total_ecdlp_ok"] = total_ecdlp_ok
    out["violations"] = violations
    out["hypothesis_supported"] = (
        violations == 0
        and total_hom_ok == total_hom_checks
        and total_dual_ok == total_dual_checks
        and total_rev_dual_ok == total_rev_dual_checks
        and total_ecdlp_ok == total_ecdlp_checks
    )

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
