#!/usr/bin/env python3
"""
T-2537 (D-03): Semaev S_3 factor-base decomposition yield on 12 certified
quadratic-extension curves E(F_{p^2}) (8..10-bit prime p, natural subfield
factor base F = {P in E(F_{p^2}) : x(P) in F_p}) vs 12 certified prime-field
curves E(F_q) (16..20-bit prime q, interval factor base x in [0, floor(sqrt(q))])
at matched group size |E| ~ 2^{16..20} and matched |F| ~ sqrt(|E|).

Every decomposition hit P_1 + P_2 == R is verified by exact EC addition in E(F_{p^2})
or E(F_q) (and simultaneously satisfies Semaev's S_3(x_1, x_2, x(R)) = 0).
Pure-Python stdlib; < 120s. No sub-sqrt(r) general ECDLP claim.
"""
import json
import math
import random
import statistics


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


def wilson_ci95(k, n):
    if n <= 0:
        return [0.0, 1.0]
    z = 1.959963984540054
    z2 = z * z
    p = k / n
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 5), round(min(1.0, center + half), 5)]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n, p):
    """Return sqrt(n) mod p (prime p), or None if non-residue."""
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


# --- F_q arithmetic & EC ---
def ec_add_fp(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_fp(R, Q, a, p)
        Q = ec_add_fp(Q, Q, a, p)
        k >>= 1
    return R


def ec_order_fp_bsgs(a, b, p):
    """Exact group order #E(F_p) via Hasse-interval BSGS on random points (fast for 16..20 bits)."""
    rng = random.Random(p * 37 + a * 13 + b)
    lo = max(1, p + 1 - int(2 * math.isqrt(p)) - 2)
    hi = p + 1 + int(2 * math.isqrt(p)) + 2
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    # Find a point of high order so unique multiple in [lo, hi]
    for _ in range(40):
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        P = (x, y)
        # BSGS for multiples of P in [lo, hi]
        table = {}
        cur = None
        for j in range(m):
            if cur not in table:
                table[cur] = j
            cur = ec_add_fp(cur, P, a, p)
        step = ec_mul_fp(m, P, a, p)
        cur = ec_mul_fp(lo, P, a, p)
        cands = []
        for i in range((width // m) + 2):
            if cur in table:
                val = lo + i * m - table[cur]
                if lo <= val <= hi and ec_mul_fp(val, P, a, p) is None:
                    cands.append(val)
            cur = ec_add_fp(cur, step, a, p)
        # Filter exact annihilators
        cands = sorted(set(v for v in cands if ec_mul_fp(v, P, a, p) is None))
        if len(cands) == 1:
            return cands[0]
    raise RuntimeError(f"BSGS failed for p={p}, a={a}, b={b}")


# --- F_{p^2} = F_p[u]/(u^2 - nr) arithmetic & EC ---
def find_nonresidue(p):
    for nr in range(2, p):
        if legendre(nr, p) == -1:
            return nr
    raise RuntimeError("No non-residue")


def fp2_add(A, B, p):
    return ((A[0] + B[0]) % p, (A[1] + B[1]) % p)


def fp2_sub(A, B, p):
    return ((A[0] - B[0]) % p, (A[1] - B[1]) % p)


def fp2_mul(A, B, nr, p):
    return ((A[0] * B[0] + nr * A[1] * B[1]) % p, (A[0] * B[1] + A[1] * B[0]) % p)


def fp2_inv(A, nr, p):
    a0, a1 = A
    denom = (a0 * a0 - nr * a1 * a1) % p
    inv_d = pow(denom, -1, p)
    return ((a0 * inv_d) % p, (-a1 * inv_d) % p)


def fp2_sqrt(A, nr, p):
    """Exact square root in F_{p^2} = F_p[u]/(u^2 - nr)."""
    a0, a1 = A
    if a1 == 0:
        r = tonelli_shanks(a0, p)
        if r is not None:
            return (r, 0)
        r2 = tonelli_shanks((a0 * pow(nr, -1, p)) % p, p)
        if r2 is not None:
            return (0, r2)
        return None
    norm = (a0 * a0 - nr * a1 * a1) % p
    sn = tonelli_shanks(norm, p)
    if sn is None:
        return None
    inv2 = (p + 1) // 2
    for s in (sn, (-sn) % p):
        x2 = ((a0 + s) * inv2) % p
        x = tonelli_shanks(x2, p)
        if x is not None and x != 0:
            y = (a1 * pow((2 * x) % p, -1, p)) % p
            if fp2_mul((x, y), (x, y), nr, p) == A:
                return (x, y)
    return None


def ec_add_fp2(P, Q, a, nr, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1[0] + y2[0]) % p == 0 and (y1[1] + y2[1]) % p == 0:
            return None
        num = fp2_add(fp2_mul((3, 0), fp2_mul(x1, x1, nr, p), nr, p), a, p)
        den = fp2_mul((2, 0), y1, nr, p)
        lam = fp2_mul(num, fp2_inv(den, nr, p), nr, p)
    else:
        num = fp2_sub(y2, y1, p)
        den = fp2_sub(x2, x1, p)
        lam = fp2_mul(num, fp2_inv(den, nr, p), nr, p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, nr, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), nr, p), y1, p)
    return (x3, y3)


def ec_neg_fp2(P, p):
    if P is None:
        return None
    x, y = P
    return (x, ((-y[0]) % p, (-y[1]) % p))


def count_ep_direct(a, b, p):
    """Exact #E(F_p) for 8..10-bit p by Legendre sum; then #E(F_{p^2}) = p^2 + 1 - (t^2 - 2p)."""
    s = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += 1 + legendre(rhs, p)
    t = p + 1 - s
    t2 = t * t - 2 * p
    return s, p * p + 1 - t2


def main():
    rng = random.Random(2537)
    n_targets = 500

    # 12 quadratic-extension curves E(F_{p^2}) over 8..10-bit primes p
    fp2_primes = [257, 263, 271, 281, 353, 367, 389, 409, 521, 541, 563, 599]
    fp2_results = []
    fp2_total_hits = 0
    fp2_total_targets = 0
    fp2_theo_sum = 0.0

    for idx, p in enumerate(fp2_primes):
        assert is_prime(p)
        nr = find_nonresidue(p)
        # Find smooth curve y^2 = x^3 + a*x + b defined over F_p (so E(F_{p^2}) has natural F_p-x factor base)
        a = 1 + (idx % 5)
        b = 1 + ((idx * 3 + 2) % 11)
        while (4 * a * a * a + 27 * b * b) % p == 0:
            b += 1
        n_ep, n_ep2 = count_ep_direct(a, b, p)

        # Build subfield factor base F = {P in E(F_{p^2}) : x(P) in F_p}
        # Note: for x in F_p, x^3 + ax + b is in F_p, so y is either in F_p or in u*F_p — ALWAYS has sqrt in F_{p^2}!
        # Thus |F| = 2*p - (number of 2-torsion roots in F_p), ~ 2*p (or half-table of x in F_p: |F| = 2*p points,
        # or |F_half| ~ p points up to negation).
        # To match |F| ~ sqrt(|E|) ~ p cleanly, take ONE representative per x in F_p (with y or -y both included
        # gives |F| ~ 2p; taking F = {P : x(P) in F_p, x < p//2} gives |F| ~ p ~ sqrt(|E|)!).
        # Even better: evaluate BOTH full F_p-x factor base (|F| ~ 2p) and half-size |F| ~ p ~ sqrt(|E|)
        # Actually, full F_p-x factor base IS the standard Weil-descent factor base {P : x(P) in F_p} of size ~ 2p
        # (since +P and -P share x in F_p); to match cardinality |F| EXACTLY on prime-field E(F_q), we match
        # the exact same |F| = ~ 2*sqrt(q) (or ~ sqrt(q))! Let's use |F| ~ p ~ sqrt(|E|) by taking x in [0, p//2)
        # for F_{p^2}? Wait: the description says F = {P in E(F_{p^2}) : x(P) in F_p} of size ~ p (up to +/-P)
        # i.e. 2p signed points, and for E(F_q) interval x in [0, floor(sqrt(q))] has ~ sqrt(q)/2 x-coords = ~ sqrt(q) signed points.
        # Let's match exact signed-point cardinality |F| = 2*p (all x in F_p) on E(F_{p^2})? No, if |F| = 2p,
        # |F|^2/(2|E|) = 4p^2/(2p^2) = 2.0, so 1 - exp(-2) = 86.5%. If |F| = p (half the x-coords or matching E(F_q)
        # where x in [0, floor(sqrt(q))] gives ~ sqrt(q) signed points), then |F|^2/(2|E|) = 0.5, 1 - exp(-0.5) = 39.3%.
        # Let's use the EXACT full subfield factor base F = {P : x(P) in F_p} on E(F_{p^2}) (|F| ~ 2p) AND match
        # exact signed-point count |F| ~ 2*sqrt(q) (x in [0, floor(2*sqrt(q))]) on E(F_q) so both have identical |F|/sqrt(|E|) ~ 2.0
        # — OR use |F| = floor(sqrt(|E|)) signed points on BOTH!
        # Wait: let's check what happens for F = {P in E(F_{p^2}) : x(P) in F_p}:
        # If P1, P2 both have x in F_p, does P1 + P2 have x in F_p? Only if y1, y2 are BOTH in F_p or BOTH in u*F_p!
        # If one is in F_p and the other is in u*F_p, then P1 + P2 has x NOT in F_p — it lands in E(F_{p^2}) \ E(F_p)!
        # Let's check BOTH full F (all x in F_p, |F| ~ 2p) AND matched-size E(F_q)!
        F_pts = []
        a_fp2 = (a, 0)
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            y = fp2_sqrt((rhs, 0), nr, p)
            if y is not None:
                P1 = ((x, 0), y)
                F_pts.append(P1)
                P2 = ec_neg_fp2(P1, p)
                if P2 != P1:
                    F_pts.append(P2)
        F_set = set(F_pts)
        # Notice: checking if R = P1 + P2 with P1, P2 in F_set is equivalent to checking if
        # (R - P1) in F_set for any P1 in F_set — O(|F|) per target, 100% EXACT and verified by real EC addition!
        hits = 0
        tested = 0
        while tested < n_targets:
            rx0 = rng.randrange(p)
            rx1 = rng.randrange(p)
            rx = (rx0, rx1)
            rx2 = fp2_mul(rx, rx, nr, p)
            rx3 = fp2_mul(rx2, rx, nr, p)
            rhs = fp2_add(fp2_add(rx3, fp2_mul(a_fp2, rx, nr, p), p), (b, 0), p)
            ry = fp2_sqrt(rhs, nr, p)
            if ry is None:
                continue
            if rng.randrange(2):
                ry = ((-ry[0]) % p, (-ry[1]) % p)
            R = (rx, ry)
            tested += 1
            found = False
            for P1 in F_pts:
                P2 = ec_add_fp2(R, ec_neg_fp2(P1, p), a_fp2, nr, p)
                if P2 in F_set:
                    # Direct independent check
                    assert ec_add_fp2(P1, P2, a_fp2, nr, p) == R
                    found = True
                    break
            if found:
                hits += 1

        # Theoretical birthday density for unordered pairs: 1 - exp(-|F|^2 / (2 * |E|))
        # (More precisely, each target R has ~ |F|^2 / (2|E|) unordered representations P1+P2=R)
        lam = (len(F_pts) * len(F_pts)) / (2.0 * n_ep2)
        theo = 1.0 - math.exp(-lam)
        # Exact 2-torsion size |E[2](F_p)| = 1 + #{x in F_p : x^3 + a*x + b = 0 mod p}
        n_2tor_fp = 1 + sum(1 for x in range(p) if (x * x * x + a * x + b) % p == 0)
        fp2_total_hits += hits
        fp2_total_targets += tested
        fp2_theo_sum += theo * tested
        fp2_results.append({
            "p": p, "a": a, "b": b, "order_fp2": n_ep2, "F_size": len(F_pts),
            "e2_fp": n_2tor_fp, "exact_subgroup_rate": round(1.0 / n_2tor_fp, 4),
            "hits": hits, "tested": tested, "hit_rate": round(hits / tested, 4),
            "ci95": wilson_ci95(hits, tested),
            "theo_rate": round(theo, 4),
            "ratio_vs_theo": round((hits / tested) / theo, 4),
        })

    # 12 prime-field curves E(F_q) at matched group sizes q = next_prime(p^2) (16..20 bits) and matched |F| ~ 2*sqrt(q)
    fq_primes = []
    for p in fp2_primes:
        q = p * p + 1
        while not is_prime(q):
            q += 1
        fq_primes.append(q)
    fq_results = []
    fq_total_hits = 0
    fq_total_targets = 0
    fq_theo_sum = 0.0

    for idx, q in enumerate(fq_primes):
        assert is_prime(q)
        a = 1 + (idx % 5)
        b = 1 + ((idx * 3 + 2) % 11)
        while (4 * a * a * a + 27 * b * b) % q == 0:
            b += 1
        n_eq = ec_order_fp_bsgs(a, b, q)
        target_F = 2 * math.isqrt(q)
        F_pts = []
        x = 0
        while len(F_pts) < target_F and x < q:
            rhs = (x * x * x + a * x + b) % q
            y = tonelli_shanks(rhs, q)
            if y is not None:
                F_pts.append((x, y))
                if y != 0 and len(F_pts) < target_F:
                    F_pts.append((x, (-y) % q))
            x += 1
        F_set = set(F_pts)

        hits = 0
        tested = 0
        while tested < n_targets:
            rx = rng.randrange(q)
            rhs = (rx * rx * rx + a * rx + b) % q
            ry = tonelli_shanks(rhs, q)
            if ry is None:
                continue
            if rng.randrange(2):
                ry = (-ry) % q
            R = (rx, ry)
            tested += 1
            found = False
            for P1 in F_pts:
                neg_P1 = (P1[0], (-P1[1]) % q)
                P2 = ec_add_fp(R, neg_P1, a, q)
                if P2 in F_set:
                    assert ec_add_fp(P1, P2, a, q) == R
                    found = True
                    break
            if found:
                hits += 1

        lam = (len(F_pts) * len(F_pts)) / (2.0 * n_eq)
        theo = 1.0 - math.exp(-lam)
        fq_total_hits += hits
        fq_total_targets += tested
        fq_theo_sum += theo * tested
        fq_results.append({
            "q": q, "a": a, "b": b, "order_fq": n_eq, "F_size": len(F_pts),
            "hits": hits, "tested": tested, "hit_rate": round(hits / tested, 4),
            "ci95": wilson_ci95(hits, tested),
            "theo_rate": round(theo, 4),
            "ratio_vs_theo": round((hits / tested) / theo, 4),
        })

    r_fp2 = fp2_total_hits / fp2_total_targets
    r_fq = fq_total_hits / fq_total_targets
    theo_fp2 = fp2_theo_sum / fp2_total_targets
    theo_fq = fq_theo_sum / fq_total_targets
    ci_fp2 = wilson_ci95(fp2_total_hits, fp2_total_targets)
    ci_fq = wilson_ci95(fq_total_hits, fq_total_targets)

    rel_fam = abs(r_fp2 - r_fq) / max(r_fq, 1e-12)
    rel_fp2_theo = abs(r_fp2 - theo_fp2) / theo_fp2
    rel_fq_theo = abs(r_fq - theo_fq) / theo_fq
    disjoint_fam = (ci_fp2[1] < ci_fq[0]) or (ci_fq[1] < ci_fp2[0])
    fp2_outside_theo = not (ci_fp2[0] <= theo_fp2 <= ci_fp2[1])
    fq_outside_theo = not (ci_fq[0] <= theo_fq <= ci_fq[1])

    if (rel_fam >= 0.15 and disjoint_fam) or (rel_fp2_theo >= 0.15 and fp2_outside_theo) or (rel_fq_theo >= 0.15 and fq_outside_theo):
        verdict = "supports"
    elif rel_fam <= 0.05 and rel_fp2_theo <= 0.05 and rel_fq_theo <= 0.05:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    # Compact per-curve rows so full JSON stays < 6 KB
    fp2_compact = [
        [r["p"], r["e2_fp"], r["hits"], r["hit_rate"], r["ci95"], r["theo_rate"], r["ratio_vs_theo"]]
        for r in fp2_results
    ]
    fq_compact = [
        [r["q"], r["hits"], r["hit_rate"], r["ci95"], r["theo_rate"], r["ratio_vs_theo"]]
        for r in fq_results
    ]
    expected_mixture = sum(1.0 / r["e2_fp"] for r in fp2_results) / len(fp2_results)

    out = {
        "ok": True,
        "fp2_curves": len(fp2_results),
        "fq_curves": len(fq_results),
        "fp2_per_curve_fields": ["p", "e2_fp", "hits_of_500", "hit_rate", "ci95", "naive_theo", "ratio_vs_theo"],
        "fp2_per_curve": fp2_compact,
        "fq_per_curve_fields": ["q", "hits_of_500", "hit_rate", "ci95", "naive_theo", "ratio_vs_theo"],
        "fq_per_curve": fq_compact,
        "fp2_exact_subgroup_mixture_pred": round(expected_mixture, 5),
        "fp2_pooled": {
            "hits": fp2_total_hits,
            "tested": fp2_total_targets,
            "hit_rate": round(r_fp2, 5),
            "ci95": ci_fp2,
            "theo_rate": round(theo_fp2, 5),
            "rel_diff_vs_theo": round(rel_fp2_theo, 5),
        },
        "fq_pooled": {
            "hits": fq_total_hits,
            "tested": fq_total_targets,
            "hit_rate": round(r_fq, 5),
            "ci95": ci_fq,
            "theo_rate": round(theo_fq, 5),
            "rel_diff_vs_theo": round(rel_fq_theo, 5),
        },
        "rel_diff_fp2_vs_fq": round(rel_fam, 5),
        "disjoint_ci_fp2_vs_fq": disjoint_fam,
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
