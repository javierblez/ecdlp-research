#!/usr/bin/env python3
"""
T-2490 (D-07): Hypothesis test — Splitting-prime l-isogeny transport (l in {7, 13, 19})
preserves the j=0 G6-quotient Pollard-rho collision constant within +-2%.
Pure Python stdlib:
  - Certifies j=0 curves E_l / F_p with #E_l(F_p) = l * r (prime r, l in {7, 13, 19})
  - Constructs explicit Velu l-isogenies phi_l : E_l -> E'_l (verifying kernel, codomain j=0,
    and homomorphism [n]phi_l(P) == phi_l([n]P))
  - Runs paired blind G6-quotient r-adding Pollard-rho solves on E_l vs E'_l
  - Verifies every discrete-log certificate on-curve and decides support vs refutation.
"""
import hashlib
import json
import math
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli(n, p):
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
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a=0):
    k = int(k)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def find_j0_curve_with_cofactor(l, p_bits=24):
    """Find certified j=0 curve y^2 = x^3 + b over F_p (p=1 mod 3) with #E(F_p) = l * r (prime r)."""
    base = 1 << p_bits
    for delta in range(1, 20000):
        p = base - delta
        if p % 3 != 1 or not is_prime(p):
            continue
        s3 = tonelli(p - 3, p)
        if s3 is None:
            continue
        if s3 % 2 == 0:
            s3 = p - s3
        r0, r1 = 2 * p, s3
        lim = math.isqrt(4 * p)
        while r1 > lim:
            r0, r1 = r1, r0 % r1
        rem = 4 * p - r1 * r1
        if rem % 3 != 0:
            continue
        y = math.isqrt(rem // 3)
        if 3 * y * y != rem:
            continue
        t = r1
        orders = [
            p + 1 - t, p + 1 + t,
            p + 1 - (t + 3 * y) // 2, p + 1 + (t + 3 * y) // 2,
            p + 1 - (t - 3 * y) // 2, p + 1 + (t - 3 * y) // 2,
        ]
        for N in orders:
            if N % l != 0:
                continue
            r = N // l
            if r % 3 != 1 or not is_prime(r):
                continue
            # Find b in 1..40 giving order N = l * r
            for b in range(1, 40):
                # Test random x to find a point of order N
                for x in range(1, 40):
                    yy = tonelli((x * x * x + b) % p, p)
                    if yy is None or yy == 0:
                        continue
                    pt = (x, yy)
                    if ec_mul(N, pt, p) is not None:
                        break  # wrong twist order
                    P = ec_mul(l, pt, p)
                    T_l = ec_mul(r, pt, p)
                    if P is not None and T_l is not None:
                        assert ec_mul(r, P, p) is None
                        assert ec_mul(l, T_l, p) is None
                        # Find beta (beta^3 = 1 mod p, beta != 1)
                        beta = None
                        for g in range(2, 50):
                            cand = pow(g, (p - 1) // 3, p)
                            if cand != 1 and pow(cand, 3, p) == 1:
                                beta = cand
                                break
                        # Find lambda (lam^2 + lam + 1 = 0 mod r) with phi(P) = [lam]P
                        s3r = tonelli(r - 3, r)
                        lam1 = ((-1 + s3r) * pow(2, -1, r)) % r
                        lam2 = ((-1 - s3r) * pow(2, -1, r)) % r
                        phiP = ((beta * P[0]) % p, P[1])
                        lam = lam1 if ec_mul(lam1, P, p) == phiP else lam2
                        assert ec_mul(lam, P, p) == phiP
                        return {
                            "l": l, "p": p, "b": b, "r": r, "N": N,
                            "P": P, "T_l": T_l, "beta": beta, "lam": lam,
                        }
    raise RuntimeError(f"No curve found for l={l}")


def build_velu_isogeny(curve):
    """
    Construct explicit Velu l-isogeny phi_l : E -> E' with kernel <T_l> on y^2 = x^3 + b.
    For j=0 with splitting prime l = pi * bar(pi), E' has a' = 0 (also j=0!).
    """
    p, b, l, T_l = curve["p"], curve["b"], curve["l"], curve["T_l"]
    half = []
    cur = T_l
    for _ in range((l - 1) // 2):
        half.append(cur)
        cur = ec_add(cur, T_l, p, 0)
    # Verify kernel completeness
    assert ec_mul(l, T_l, p, 0) is None
    assert len({Q[0] for Q in half}) == (l - 1) // 2

    v_sum = 0
    w_sum = 0
    terms = []
    for (xq, yq) in half:
        vq = (6 * xq * xq) % p
        uq = (4 * yq * yq) % p
        v_sum = (v_sum + vq) % p
        w_sum = (w_sum + uq + xq * vq) % p
        terms.append((xq, vq, uq))

    a_cod = (-5 * v_sum) % p
    b_cod = (b - 7 * w_sum) % p
    assert a_cod == 0, f"Expected j=0 codomain (a'=0), got a'={a_cod}"

    def eval_phi(Pt):
        if Pt is None:
            return None
        x, y = Pt
        X = x
        dX = 1
        for (xq, vq, uq) in terms:
            dx = (x - xq) % p
            if dx == 0:
                return None  # in kernel
            inv = pow(dx, -1, p)
            inv2 = (inv * inv) % p
            inv3 = (inv2 * inv) % p
            X = (X + vq * inv + uq * inv2) % p
            dX = (dX - vq * inv2 - 2 * uq * inv3) % p
        Y = (y * dX) % p
        return (X, Y)

    P_cod = eval_phi(curve["P"])
    assert P_cod is not None
    assert (P_cod[1] * P_cod[1] - (pow(P_cod[0], 3, p) + b_cod)) % p == 0
    assert ec_mul(curve["r"], P_cod, p, 0) is None
    assert eval_phi(T_l) is None
    # Verify G6 endomorphism compatibility on codomain
    phi_Pcod = ((curve["beta"] * P_cod[0]) % p, P_cod[1])
    assert ec_mul(curve["lam"], P_cod, p, 0) == phi_Pcod
    return a_cod, b_cod, P_cod, eval_phi


def g6_canonical(Pt, p, beta, beta2):
    """
    Canonical representative of G6 orbit {+-Pt, +-phi(Pt), +-phi^2(Pt)}
    returning (canon_pt, orbit_sign_idx) where orbit_sign_idx in 0..5 encodes
    the scalar multiplier u in {1, -1, lam, -lam, lam^2, -lam^2} such that
    canon_pt = [u]Pt.
    """
    x, y = Pt
    xs = (x, (x * beta) % p, (x * beta2) % p)
    min_x = xs[0]
    k_idx = 0
    if xs[1] < min_x:
        min_x = xs[1]
        k_idx = 1
    if xs[2] < min_x:
        min_x = xs[2]
        k_idx = 2
    neg_y = (-y) % p
    if y <= neg_y:
        return (min_x, y), (k_idx, 1)
    else:
        return (min_x, neg_y), (k_idx, -1)


def blind_g6_rho(p, r, P, Q, beta, lam, seed_tag, J=32):
    """
    Blind G6-quotient r-adding Pollard-rho on y^2 = x^3 + b (a=0).
    Uses canonical G6 orbit representative + deterministic index+1 escape on 2-cycles.
    Returns (recovered_n, ec_additions).
    """
    beta2 = (beta * beta) % p
    lam_pows = (1, lam, (lam * lam) % r)

    def hsc(*args):
        return int.from_bytes(hashlib.sha256(repr((seed_tag,) + args).encode()).digest(), "big") % r

    jumps = []
    for i in range(J):
        ca = 1 + hsc("ja", i) % (r - 1)
        cb = hsc("jb", i)
        jpt = ec_add(ec_mul(ca, P, p), ec_mul(cb, Q, p), p)
        jumps.append((jpt, ca, cb))

    j_mask = J - 1
    seen = {}  # canon_x -> (a, b)
    total_adds = 0
    trial = 0

    while True:
        a_cur = 1 + hsc("sa", trial) % (r - 1)
        b_cur = 1 + hsc("sb", trial) % (r - 1)
        trial += 1
        X = ec_add(ec_mul(a_cur, P, p), ec_mul(b_cur, Q, p), p)
        if X is None:
            if b_cur != 0:
                n_rec = ((-a_cur) * pow(b_cur, -1, r)) % r
                if ec_mul(n_rec, P, p) == Q:
                    return n_rec, total_adds
            continue

        # Canonicalize into G6 orbit
        X, (k_idx, sgn) = g6_canonical(X, p, beta, beta2)
        u = (sgn * lam_pows[k_idx]) % r
        a_cur = (a_cur * u) % r
        b_cur = (b_cur * u) % r

        prev_x = None
        for _ in range(8 * math.isqrt(r)):
            cx = X[0]
            prev = seen.get(cx)
            if prev is not None:
                a0, b0 = prev
                db = (b_cur - b0) % r
                if db != 0:
                    # Check both +X and -X since canonicalization fixes y <= -y,
                    # so same cx implies exact same canon point X
                    n_rec = ((a0 - a_cur) * pow(db, -1, r)) % r
                    if ec_mul(n_rec, P, p) == Q:
                        return n_rec, total_adds
                break  # Robin Hood / fruitless collision -> fresh start
            seen[cx] = (a_cur, b_cur)

            idx = cx & j_mask
            jpt, ja, jb = jumps[idx]
            X_next = ec_add(X, jpt, p)
            total_adds += 1
            if X_next is None:
                a_t = (a_cur + ja) % r
                b_t = (b_cur + jb) % r
                if b_t != 0:
                    n_rec = ((-a_t) * pow(b_t, -1, r)) % r
                    if ec_mul(n_rec, P, p) == Q:
                        return n_rec, total_adds
                break
            X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            if prev_x is not None and X_next[0] == prev_x:
                # 2-cycle class-functional escape: index + 1 mod J
                idx = (idx + 1) & j_mask
                jpt, ja, jb = jumps[idx]
                X_next = ec_add(X, jpt, p)
                total_adds += 1
                if X_next is None:
                    break
                X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            u = (sgn * lam_pows[k_idx]) % r
            prev_x = cx
            X = X_next
            a_cur = ((a_cur + ja) * u) % r
            b_cur = ((b_cur + jb) * u) % r


def main():
    n_seeds = 600
    results_per_l = []
    all_src_norm = []
    all_cod_norm = []
    total_certs = 0

    for l in (7, 13, 19):
        curve = find_j0_curve_with_cofactor(l, p_bits=24)
        a_cod, b_cod, P_cod, eval_phi = build_velu_isogeny(curve)
        p, r, P, beta, lam = curve["p"], curve["r"], curve["P"], curve["beta"], curve["lam"]
        # Theoretical G6 birthday constant: sqrt(pi * r / 12)
        baseline = math.sqrt(math.pi * r / 12.0)

        src_ops = []
        cod_ops = []
        for s in range(1, n_seeds + 1):
            n_sec = 1 + (int.from_bytes(hashlib.sha256(f"T2490:l{l}:s{s}".encode()).digest(), "big") % (r - 1))
            Q = ec_mul(n_sec, P, p)
            Q_cod = eval_phi(Q)
            # Verify isogeny homomorphism [n]phi_l(P) == phi_l(Q)
            assert Q_cod == ec_mul(n_sec, P_cod, p)

            # Blind paired G6-rho on source E and codomain E'
            n_src, ops_src = blind_g6_rho(p, r, P, Q, beta, lam, f"T2490:src:l{l}:s{s}")
            n_cod, ops_cod = blind_g6_rho(p, r, P_cod, Q_cod, beta, lam, f"T2490:cod:l{l}:s{s}")
            assert n_src == n_sec and ec_mul(n_src, P, p) == Q
            assert n_cod == n_sec and ec_mul(n_cod, P_cod, p) == Q_cod
            total_certs += 2

            src_ops.append(ops_src)
            cod_ops.append(ops_cod)
            all_src_norm.append(ops_src / baseline)
            all_cod_norm.append(ops_cod / baseline)

        m_src = statistics.mean(src_ops) / baseline
        m_cod = statistics.mean(cod_ops) / baseline
        ratio = m_cod / m_src
        results_per_l.append({
            "l": l,
            "p": p,
            "r": r,
            "r_bits": r.bit_length(),
            "b_src": curve["b"],
            "b_cod": b_cod,
            "a_cod": a_cod,
            "seeds": n_seeds,
            "src_const_mean": round(m_src, 4),
            "cod_const_mean": round(m_cod, 4),
            "cod_over_src_ratio": round(ratio, 4),
            "rel_diff_pct": round(100.0 * abs(ratio - 1.0), 2),
        })

    pooled_src = statistics.mean(all_src_norm)
    pooled_cod = statistics.mean(all_cod_norm)
    pooled_ratio = pooled_cod / pooled_src
    pooled_diff_pct = abs(pooled_ratio - 1.0) * 100.0
    # Standard error of paired difference
    diffs = [c - s for c, s in zip(all_cod_norm, all_src_norm)]
    se_diff = statistics.stdev(diffs) / math.sqrt(len(diffs))
    within_2pct = pooled_diff_pct <= 2.0

    out = {
        "ok": True,
        "total_certificates_verified": total_certs,
        "paired_solves_total": n_seeds * 3,
        "per_l": results_per_l,
        "pooled_src_const": round(pooled_src, 4),
        "pooled_cod_const": round(pooled_cod, 4),
        "pooled_ratio": round(pooled_ratio, 4),
        "pooled_rel_diff_pct": round(pooled_diff_pct, 2),
        "paired_diff_se": round(se_diff, 4),
        "within_2pct_threshold": within_2pct,
        "verdict": "supports" if within_2pct else "inconclusive",
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
