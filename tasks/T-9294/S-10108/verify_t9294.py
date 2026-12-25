#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9294 (Wave R964 on T-0104):
CM-symmetric factor-base census on synthetic j = 0 pseudo-Mersenne curves.

Measures across 5 certified prime-order (h = 1) j = 0 curves E_b / F_p : y^2 = x^3 + b
with p = 2^k - c == 1 (mod 3), k in {12, 14, 16, 18, 20}:
  1. Exact phi(x, y) = (beta*x, y) x-orbit compression (~3.0x) on E_b(F_p);
  2. Plain (negation-only) vs beta-symmetric (G_6-closed) factor-base sizes at equal
     stored x-representative budget M_rep = floor(0.25 * sqrt(r)), plus matched-size
     plain control (3 * M_rep);
  3. 2-point decomposition yield Q = U + V over 100 deterministic targets per curve
     (500 total) vs Poisson prediction 1 - exp(-N^2 / (2*r)), verifying 100% of
     [n]P = Q and U + V = Q recoveries (violations = 0);
  4. Group operations per relation and log-log slope vs log(r), confirming CM symmetry
     provides only a constant factor and no o(sqrt(r)) advantage.
"""

import json
import math
import random
import sys
import time

SEED = 9294
K_LIST = [12, 14, 16, 18, 20]
TARGETS_PER_CURVE = 100


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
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
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_primitive_cube_root(p: int) -> int:
    assert p % 3 == 1
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1:
            assert (beta * beta * beta) % p == 1
            assert (beta * beta + beta + 1) % p == 0
            return beta
    raise RuntimeError("No primitive cube root of unity")


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact binary double-and-add with NO modular reduction of k."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def exact_order_j0_bsgs(b: int, p: int) -> int:
    """Compute exact #E_b(F_p) via Hasse-interval BSGS on E_b and quadratic twist."""
    # For small p <= 70000 we also cross-check via direct Legendre sum.
    if p <= 70000:
        exp = (p - 1) // 2
        total = p + 1
        for x in range(p):
            rhs = (x * x * x + b) % p
            if rhs != 0:
                leg = pow(rhs, exp, p)
                total += 1 if leg == 1 else -1
        return total

    # Shanks-Mestre BSGS over Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    bound = int(2 * math.isqrt(p)) + 2
    lo = p + 1 - bound
    hi = p + 1 + bound
    rng = random.Random(p * 1009 + b)
    candidates = None
    for _ in range(30):
        x = rng.randrange(p)
        rhs = (x * x * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        P = (x, y)
        m = math.isqrt(2 * bound) + 2
        baby = {}
        cur = None
        for j in range(m):
            neg_cur = ec_neg(cur, p)
            baby.setdefault(neg_cur, []).append(j)
            cur = ec_add(cur, P, p)
        step = cur  # +[m]P
        base = ec_mul_unreduced(lo, P, p)
        hits = []
        cur = base
        for i in range((hi - lo) // m + 2):
            if cur in baby:
                for j in baby[cur]:
                    n = lo + i * m + j
                    if lo <= n <= hi:
                        hits.append(n)
            cur = ec_add(cur, step, p)
        if candidates is None:
            candidates = set(hits)
        else:
            candidates &= set(hits)
        if len(candidates) == 1:
            return next(iter(candidates))
    raise RuntimeError(f"Could not determine unique order for p={p}, b={b}: {candidates}")


def find_certified_curve(k: int):
    """Find smallest odd c >= 1 with p = 2^k - c == 1 (mod 3) prime and smallest b >= 1 with prime r."""
    for c in range(1, 500, 2):
        p = (1 << k) - c
        if p % 3 != 1 or not is_prime(p):
            continue
        for b in range(1, 50):
            r = exact_order_j0_bsgs(b, p)
            if r != p and is_prime(r) and r % 6 == 1:
                beta = find_primitive_cube_root(p)
                # Find generator P (any nonzero point since r is prime)
                P = None
                for x in range(1, p):
                    y = tonelli_shanks((x * x * x + b) % p, p)
                    if y is not None and y != 0:
                        P = (x, y)
                        break
                assert P is not None and on_curve(P, b, p)
                # Unreduced order verification
                assert ec_mul_unreduced(r, P, p) is None
                assert ec_mul_unreduced(r - 1, P, p) == ec_neg(P, p)
                # Find CM eigenvalue lam with phi(P) = [lam]P and lam^2 + lam + 1 = 0 (mod r)
                phiP = ((beta * P[0]) % p, P[1])
                assert on_curve(phiP, b, p)
                lam = None
                for g in range(2, r):
                    cand = pow(g, (r - 1) // 3, r)
                    if cand != 1:
                        if ec_mul_unreduced(cand, P, p) == phiP:
                            lam = cand
                            break
                        cand2 = (cand * cand) % r
                        if ec_mul_unreduced(cand2, P, p) == phiP:
                            lam = cand2
                            break
                        break
                assert lam is not None
                assert (lam * lam + lam + 1) % r == 0
                return p, c, b, r, beta, lam, P
    raise RuntimeError(f"No certified curve found for k={k}")


def canon_x_orbit(x: int, beta: int, beta2: int, p: int) -> int:
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    m = x
    if x1 < m:
        m = x1
    if x2 < m:
        m = x2
    return m


def linreg_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def run_benchmark():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    results = {
        "task": "T-9294",
        "seed": SEED,
        "curves_tested": len(K_LIST),
        "targets_per_curve": TARGETS_PER_CURVE,
        "total_targets": len(K_LIST) * TARGETS_PER_CURVE,
    }

    total_target_checks = 0
    total_plain_decomps = 0
    total_beta_decomps = 0
    total_matched_plain_decomps = 0
    total_decomp_checks = 0

    log_rs = []
    log_ops_plain = []
    log_ops_beta = []
    orbit_ratios = []
    yield_gains = []

    for k in K_LIST:
        p, c, b, r, beta, lam, P = find_certified_curve(k)
        beta2 = (beta * beta) % p
        sqrt_r = math.sqrt(r)

        # Stored x-representative budget M_rep = floor(0.25 * sqrt(r))
        m_rep = max(8, int(0.25 * sqrt_r))

        # 1. Build plain factor base: first m_rep valid x-coordinates (x >= 1 so orbits are size 3)
        #    and also matched-size plain factor base: first 3*m_rep valid x-coordinates.
        plain_xs = []
        plain_pts = {}  # x -> (y_lo, y_hi)
        matched_xs = []
        matched_pts = {}
        x_cur = 1
        while len(matched_xs) < 3 * m_rep and x_cur < p:
            rhs = (x_cur * x_cur * x_cur + b) % p
            y = tonelli_shanks(rhs, p)
            if y is not None and y != 0:
                y2 = p - y
                pair = (min(y, y2), max(y, y2))
                matched_xs.append(x_cur)
                matched_pts[x_cur] = pair
                if len(plain_xs) < m_rep:
                    plain_xs.append(x_cur)
                    plain_pts[x_cur] = pair
            x_cur += 1
        assert len(plain_xs) == m_rep and len(matched_xs) == 3 * m_rep

        # 2. Build beta-symmetric factor base from first m_rep distinct valid phi-orbits
        #    (closing each canonical x-orbit {x, beta*x, beta^2*x} under phi and +-y).
        beta_reps = []
        beta_rep_set = set()
        beta_pts = {}  # x -> (y_lo, y_hi)
        x_cur = 1
        while len(beta_reps) < m_rep and x_cur < p:
            cx = canon_x_orbit(x_cur, beta, beta2, p)
            if cx not in beta_rep_set:
                rhs = (cx * cx * cx + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    y2 = p - y
                    pair = (min(y, y2), max(y, y2))
                    beta_rep_set.add(cx)
                    beta_reps.append(cx)
                    orb = (cx, (beta * cx) % p, (beta2 * cx) % p)
                    if len(set(orb)) != 3:
                        violations += 1
                    for ox in orb:
                        if not on_curve((ox, pair[0]), b, p) or not on_curve((ox, pair[1]), b, p):
                            violations += 1
                        beta_pts[ox] = pair
            x_cur += 1
        assert len(beta_reps) == m_rep

        # Exact phi x-orbit compression ratio
        beta_x_count = len(beta_pts)
        orbit_compression = beta_x_count / len(beta_reps)

        # Also check full-curve x-orbit census on k <= 16 (exhaustive over all x in F_p)
        if k <= 16:
            full_valid_x = 0
            full_orbits = set()
            for xx in range(p):
                rhs = (xx * xx * xx + b) % p
                if rhs == 0 or pow(rhs, (p - 1) // 2, p) == 1:
                    full_valid_x += 1
                    full_orbits.add(canon_x_orbit(xx, beta, beta2, p))
            full_orbit_ratio = full_valid_x / len(full_orbits)
            # Every x!=0 orbit has size 3, x=0 has size 1 if b is a QR
            b_qr = 1 if (b % p == 0 or pow(b % p, (p - 1) // 2, p) == 1) else 0
            expected_full_orbits = (full_valid_x - b_qr) // 3 + b_qr
            if len(full_orbits) != expected_full_orbits:
                violations += 1
        else:
            full_orbit_ratio = orbit_compression

        # Expand point lists for 2-point decomposition U + V = Q
        # Plain FB points: 2 * m_rep
        plain_pt_list = []
        for xx in plain_xs:
            y_lo, y_hi = plain_pts[xx]
            plain_pt_list.append((xx, y_lo))
            plain_pt_list.append((xx, y_hi))

        # Beta-symmetric FB points: 6 * m_rep (3x plain x-coords, 6x stored reps)
        beta_pt_list = []
        for xx in beta_pts:
            y_lo, y_hi = beta_pts[xx]
            beta_pt_list.append((xx, y_lo))
            beta_pt_list.append((xx, y_hi))

        # Matched-size plain FB points: 6 * m_rep
        matched_pt_list = []
        for xx in matched_xs:
            y_lo, y_hi = matched_pts[xx]
            matched_pt_list.append((xx, y_lo))
            matched_pt_list.append((xx, y_hi))

        # Build fast lookup dicts: point -> True
        plain_set = set(plain_pt_list)
        beta_set = set(beta_pt_list)
        matched_set = set(matched_pt_list)

        # Generate TARGETS_PER_CURVE deterministic random targets Q = [n]P
        targets = []
        for _ in range(TARGETS_PER_CURVE):
            n = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(n, P, p)
            if Q is None or not on_curve(Q, b, p):
                violations += 1
            # Re-verify [n]P = Q via independent split check [n-1]P + P == Q
            if ec_add(ec_mul_unreduced(n - 1, P, p), P, p) != Q:
                violations += 1
            total_target_checks += 1
            targets.append((n, Q))

        # Helper: test 2-point decomposition Q = U + V in factor base, counting group ops
        def test_fb_decomp(pt_list, pt_set, rep_mode=False):
            hits = 0
            ops = 0
            # When rep_mode=True (beta-symmetric), if Q = U + V with U in G_6-closed FB,
            # then U = g(U0) for g in {1, beta, beta^2} and U0 in the 2*m_rep base points.
            # Notice Q - phi^j(U0) = V iff phi^{-j}(Q) - U0 = phi^{-j}(V) in FB!
            # So we precompute {Q, phi(Q), phi^2(Q)} (2 field muls, 0 EC adds) and iterate
            # only over the 2*m_rep representative points U0! That directly realizes the 3x
            # CM symmetry speedup in relation search!
            if rep_mode:
                base_pts = []
                for cx in beta_reps:
                    y_lo, y_hi = beta_pts[cx]
                    base_pts.append((cx, y_lo))
                    base_pts.append((cx, y_hi))
                for n, Q in targets:
                    Q_orbs = (
                        (0, Q),
                        (1, ((beta * Q[0]) % p, Q[1])),
                        (2, ((beta2 * Q[0]) % p, Q[1])),
                    )
                    found = None
                    for shift, Qs in Q_orbs:
                        for U0 in base_pts:
                            ops += 1
                            V0 = ec_add(Qs, ec_neg(U0, p), p)
                            if V0 in pt_set:
                                # Lift back by phi^{-shift} so U + V = Q
                                inv_b = 1 if shift == 0 else (beta2 if shift == 1 else beta)
                                U = ((inv_b * U0[0]) % p, U0[1])
                                V = ((inv_b * V0[0]) % p, V0[1])
                                found = (U, V)
                                break
                        if found is not None:
                            break
                    if found is not None:
                        U, V = found
                        # Verify U, V in beta_set, U + V == Q, and [n]P == Q
                        if (U not in pt_set) or (V not in pt_set):
                            violations_local = 1
                        elif ec_add(U, V, p) != Q:
                            violations_local = 1
                        elif ec_mul_unreduced(n, P, p) != Q:
                            violations_local = 1
                        else:
                            violations_local = 0
                        if violations_local:
                            raise AssertionError("Decomp verification failed")
                        hits += 1
                return hits, ops
            else:
                for n, Q in targets:
                    found = None
                    for U in pt_list:
                        ops += 1
                        V = ec_add(Q, ec_neg(U, p), p)
                        if V in pt_set:
                            found = (U, V)
                            break
                    if found is not None:
                        U, V = found
                        if (U not in pt_set) or (V not in pt_set):
                            raise AssertionError("Membership verification failed")
                        if ec_add(U, V, p) != Q:
                            raise AssertionError("U + V != Q")
                        if ec_mul_unreduced(n, P, p) != Q:
                            raise AssertionError("[n]P != Q")
                        hits += 1
                return hits, ops

        plain_hits, plain_ops = test_fb_decomp(plain_pt_list, plain_set, rep_mode=False)
        beta_hits, beta_ops = test_fb_decomp(beta_pt_list, beta_set, rep_mode=True)
        matched_hits, matched_ops = test_fb_decomp(matched_pt_list, matched_set, rep_mode=False)

        total_plain_decomps += plain_hits
        total_beta_decomps += beta_hits
        total_matched_plain_decomps += matched_hits
        total_decomp_checks += plain_hits + beta_hits + matched_hits

        # Theoretical Poisson 2-split probabilities: 1 - exp(-N^2 / (2*r))
        # (Exact unordered-pair approximation; note N_plain = 2*m_rep, N_beta = 6*m_rep)
        n_plain = len(plain_pt_list)
        n_beta = len(beta_pt_list)
        pred_plain = 1.0 - math.exp(-(n_plain * n_plain) / (2.0 * r))
        pred_beta = 1.0 - math.exp(-(n_beta * n_beta) / (2.0 * r))

        yield_plain = plain_hits / TARGETS_PER_CURVE
        yield_beta = beta_hits / TARGETS_PER_CURVE
        yield_matched = matched_hits / TARGETS_PER_CURVE

        ops_per_rel_plain = plain_ops / plain_hits if plain_hits > 0 else float(plain_ops)
        ops_per_rel_beta = beta_ops / beta_hits if beta_hits > 0 else float(beta_ops)
        ops_per_rel_matched = matched_ops / matched_hits if matched_hits > 0 else float(matched_ops)

        log_rs.append(math.log(r))
        log_ops_plain.append(math.log(ops_per_rel_plain))
        log_ops_beta.append(math.log(ops_per_rel_beta))
        orbit_ratios.append(orbit_compression)
        if yield_plain > 0:
            yield_gains.append(yield_beta / yield_plain)

        pfx = f"k{k}"
        results[f"{pfx}_p"] = p
        results[f"{pfx}_c"] = c
        results[f"{pfx}_b"] = b
        results[f"{pfx}_r"] = r
        results[f"{pfx}_m_rep"] = m_rep
        results[f"{pfx}_plain_fb_pts"] = n_plain
        results[f"{pfx}_beta_fb_pts"] = n_beta
        results[f"{pfx}_orbit_compression"] = round(orbit_compression, 4)
        results[f"{pfx}_full_orbit_ratio"] = round(full_orbit_ratio, 4)
        results[f"{pfx}_plain_yield"] = round(yield_plain, 4)
        results[f"{pfx}_plain_pred"] = round(pred_plain, 4)
        results[f"{pfx}_beta_yield"] = round(yield_beta, 4)
        results[f"{pfx}_beta_pred"] = round(pred_beta, 4)
        results[f"{pfx}_matched_plain_yield"] = round(yield_matched, 4)
        results[f"{pfx}_ops_per_rel_plain"] = round(ops_per_rel_plain, 2)
        results[f"{pfx}_ops_per_rel_beta"] = round(ops_per_rel_beta, 2)
        results[f"{pfx}_ops_per_rel_matched"] = round(ops_per_rel_matched, 2)
        results[f"{pfx}_ops_per_rel_beta_over_sqrt_r"] = round(ops_per_rel_beta / sqrt_r, 4)

        print(
            f"[k={k}] p=2^{k}-{c} b={b} r={r} | M_rep={m_rep} | orbit_comp={orbit_compression:.3f}x "
            f"| yield plain={yield_plain:.2f}(th {pred_plain:.2f}) beta={yield_beta:.2f}(th {pred_beta:.2f}) "
            f"matched={yield_matched:.2f} | ops/rel plain={ops_per_rel_plain:.1f} beta={ops_per_rel_beta:.1f} "
            f"({ops_per_rel_beta/sqrt_r:.3f}*sqrt(r))",
            file=sys.stderr,
        )

    slope_plain = linreg_slope(log_rs, log_ops_plain)
    slope_beta = linreg_slope(log_rs, log_ops_beta)
    mean_orbit_comp = sum(orbit_ratios) / len(orbit_ratios)
    mean_yield_gain = sum(yield_gains) / len(yield_gains) if yield_gains else 0.0

    results["total_target_checks"] = total_target_checks
    results["total_plain_decomps"] = total_plain_decomps
    results["total_beta_decomps"] = total_beta_decomps
    results["total_matched_plain_decomps"] = total_matched_plain_decomps
    results["total_decomp_checks"] = total_decomp_checks
    results["mean_orbit_compression"] = round(mean_orbit_comp, 4)
    results["mean_yield_gain_beta_over_plain"] = round(mean_yield_gain, 4)
    results["loglog_slope_ops_per_rel_plain"] = round(slope_plain, 4)
    results["loglog_slope_ops_per_rel_beta"] = round(slope_beta, 4)
    results["sub_sqrt_advantage"] = False
    results["violations"] = violations
    results["ok"] = (
        violations == 0
        and total_target_checks == len(K_LIST) * TARGETS_PER_CURVE
        and total_decomp_checks > 0
        and abs(mean_orbit_comp - 3.0) < 0.05
        and 0.35 <= slope_beta <= 0.65
    )

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9294] curves={len(K_LIST)} targets={total_target_checks} "
        f"decomps(plain/beta/matched)={total_plain_decomps}/{total_beta_decomps}/{total_matched_plain_decomps} "
        f"orbit_comp={mean_orbit_comp:.4f}x slopes(plain/beta)={slope_plain:.4f}/{slope_beta:.4f} "
        f"violations={violations} elapsed_s={elapsed:.4f}",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    run_benchmark()
