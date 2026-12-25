#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8951:
Frey-Rueck reduced Tate pairing MOV attack in F_p^* (k = 1) across 10 ordinary
curves (p in [1009, 25000], odd prime r >= 53, r | #E(F_p), r | (p - 1)).

For each of 10 algorithmically discovered ordinary curves E/F_p : y^2 = x^3 + ax + b:
  1. Certifies nonsingularity (4a^3 + 27b^2 != 0 mod p), exact group order N = #E(F_p)
     via exhaustive O(p) Legendre summation, ordinariness (trace t = p + 1 - N != 0),
     odd prime r >= 53 dividing both N and p - 1 (embedding degree k = ord_r(p) = 1),
     cyclic r-Sylow subgroup (v_r(N) = 1), and unreduced [r]P = O, [r - 1]P = -P.
  2. Implements Miller's algorithm for the reduced Tate pairing
         t_r(P, Q) = f_{r,P}(Q)^((p - 1) / r) mod p
     directly in F_p^* (with divisor-shift fallback (f_{r,P}(Q + S)/f_{r,P}(S))^((p-1)/r)
     if Q hits an intermediate line/vertical zero, plus explicit direct-vs-shifted
     consistency checks).
  3. Verifies 100% non-degeneracy (t_r(P, Q) != 1 and t_r(P, Q)^r == 1 mod p) on 10
     distinct seeded random points Q in E(F_p) \\ rE(F_p) per curve (100/100 total).
  4. Verifies exact bilinearity t_r([u]P, [v]Q) == t_r(P, Q)^(u*v mod r) on 10 seeded
     (u, v) pairs per curve (100/100 total).
  5. Transfers 20 seeded ECDLP instances R_i = [s_i]P per curve (200/200 total) into
     mu_r <= F_p^* via h_i = t_r(R_i, Q), solves g^s = h_i by BSGS in mu_r, and checks
     both s_rec == s_i and unreduced [s_rec]P == R_i.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON to stdout; summary table and
wall-clock timing go to stderr only.
"""
import json
import math
import random
import sys
import time

SEED = 8951
MIN_P = 1009
MAX_P = 25000
MIN_R = 53
NUM_CURVES = 10
NONDEG_PER_CURVE = 10
BILIN_PER_CURVE = 10
ECDLP_PER_CURVE = 20
# 10 spread-out starting checkpoints across [1009, 25000]
CHECKPOINTS = [1009, 2000, 3500, 5000, 7500, 10000, 13000, 16000, 19000, 22000]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors_ge(n, min_r):
    """Return sorted distinct odd prime factors >= min_r of n."""
    facs = []
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            if d >= min_r and d % 2 == 1:
                facs.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m >= min_r and m % 2 == 1:
        facs.append(m)
    return sorted(facs, reverse=True)  # prefer larger r


def tonelli_shanks(n, p):
    """Deterministic modular square root of n mod odd prime p (returns min(y, p-y))."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return min(y, p - y)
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
    return min(r, p - r)


def legendre_point_count(p, a, b):
    """Exact O(p) Legendre-symbol point count #E(F_p) for y^2 = x^3 + a*x + b."""
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def ec_on_curve(pt, a, b, p):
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, pt, a, p):
    """Unreduced binary double-and-add scalar multiplication (never reduces k)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = ec_neg(pt, p)
        k = -k
    res = None
    acc = pt
    m = k
    while m > 0:
        if m & 1:
            res = ec_add(res, acc, a, p)
        acc = ec_add(acc, acc, a, p)
        m >>= 1
    return res


def first_affine_point(p, a, b, start_x=0):
    for x in range(start_x, p):
        rhs = (x * x % p * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    return None


def random_affine_point(rng, p, a, b):
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            if y != 0 and rng.getrandbits(1):
                y = p - y
            return (x, y)


def fast_has_r_div_order(p, a, b, r):
    """Quick Hasse-interval filter: check if a sample point is killed by an N = p+1-t
    with r | N (i.e. t == 2 mod r, |t| <= 2*sqrt(p))."""
    pt = first_affine_point(p, a, b)
    if pt is None:
        return False
    bound = 2 * math.isqrt(p) + 1
    # N = p + 1 - t with r | N and r | (p - 1) => t == 2 (mod r)
    # Candidate N values are (p - 1) + m * r for m in Z with |2 - m*r| <= bound
    base = ec_mul(p - 1, pt, a, p)
    if base is None:
        return True
    step = ec_mul(r, pt, a, p)
    if step is None:
        return True
    cur_pos = base
    cur_neg = base
    neg_step = ec_neg(step, p)
    max_m = (bound + 2) // r + 1
    for _ in range(1, max_m + 1):
        cur_pos = ec_add(cur_pos, step, a, p)
        if cur_pos is None:
            return True
        cur_neg = ec_add(cur_neg, neg_step, a, p)
        if cur_neg is None:
            return True
    return False


def discover_10_curves():
    """Find 10 distinct ordinary curves E/F_p (p in [1009, 25000]) with odd prime
    r >= 53 dividing both #E(F_p) and p - 1, and v_r(#E) = 1."""
    curves = []
    used_p = set()
    for start_p in CHECKPOINTS:
        found = None
        p = start_p if start_p % 2 == 1 else start_p + 1
        while p <= MAX_P and found is None:
            if p not in used_p and is_prime(p):
                facs = prime_factors_ge(p - 1, MIN_R)
                for r in facs:
                    for a in range(1, 16):
                        for b in range(1, 16):
                            if (4 * a * a * a + 27 * b * b) % p == 0:
                                continue
                            if not fast_has_r_div_order(p, a, b, r):
                                continue
                            N = legendre_point_count(p, a, b)
                            t = p + 1 - N
                            if t != 0 and N % r == 0 and (N // r) % r != 0:
                                found = (p, a, b, N, t, r)
                                break
                        if found is not None:
                            break
                    if found is not None:
                        break
            p += 2
        if found is None:
            raise RuntimeError(f"No curve found starting at {start_p}")
        used_p.add(found[0])
        curves.append(found)
    return curves


def miller_f(P, Q, r, a, p):
    """Evaluate normalized Miller function f_{r,P}(Q) in F_p^* (None if zero/pole hit)."""
    if P is None or Q is None:
        return None
    T = P
    num, den = 1, 1
    xq, yq = Q
    for bit in bin(r)[3:]:
        x1, y1 = T
        if y1 == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
        x2 = (lam * lam - 2 * x1) % p
        y2 = (lam * (x1 - x2) - y1) % p
        line = (yq - y1 - lam * (xq - x1)) % p
        vert = (xq - x2) % p
        num = (num * num % p * line) % p
        den = (den * den % p * vert) % p
        T = (x2, y2)

        if bit == "1":
            if T[0] == P[0]:
                if (T[1] + P[1]) % p == 0:
                    line = (xq - T[0]) % p
                    num = (num * line) % p
                    T = None
                else:
                    return None
            else:
                lam = ((P[1] - T[1]) * pow(P[0] - T[0], -1, p)) % p
                x3 = (lam * lam - T[0] - P[0]) % p
                y3 = (lam * (T[0] - x3) - T[1]) % p
                line = (yq - T[1] - lam * (xq - T[0])) % p
                vert = (xq - x3) % p
                num = (num * line) % p
                den = (den * vert) % p
                T = (x3, y3)

    if T is not None or num == 0 or den == 0:
        return None
    return (num * pow(den, -1, p)) % p


def reduced_tate(P, Q, r, a, b, p, rng=None, force_shift=False):
    """Compute k = 1 reduced Tate pairing t_r(P, Q) = f_{r,P}(Q)^((p-1)/r) mod p.

    Uses direct normalized evaluation when Q avoids intermediate zeros/poles,
    falling back to divisor shift (f_{r,P}(Q+S)/f_{r,P}(S))^((p-1)/r) mod p
    if needed (or when force_shift=True for direct-vs-shifted cross-checking).
    Returns (val, used_direct).
    """
    if P is None or Q is None:
        return 1, True
    exp = (p - 1) // r
    if not force_shift:
        val = miller_f(P, Q, r, a, p)
        if val is not None:
            return pow(val, exp, p), True
    local_rng = rng if rng is not None else random.Random(p ^ r ^ Q[0])
    for _ in range(200):
        S = random_affine_point(local_rng, p, a, b)
        QS = ec_add(Q, S, a, p)
        if QS is None:
            continue
        v_qs = miller_f(P, QS, r, a, p)
        if v_qs is None:
            continue
        v_s = miller_f(P, S, r, a, p)
        if v_s is None:
            continue
        ratio = (v_qs * pow(v_s, -1, p)) % p
        return pow(ratio, exp, p), False
    raise RuntimeError("Failed to find valid divisor shift S")


def bsgs_mu_r(g, h, r, p):
    """Solve g^s == h (mod p) for s in [0, r - 1] via BSGS in mu_r <= F_p^*."""
    m = math.isqrt(r) + 1
    table = {}
    cur = 1
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = (cur * g) % p
    inv_gm = pow(pow(g, m, p), -1, p)
    gamma = h % p
    for i in range(m + 1):
        if gamma in table:
            s = i * m + table[gamma]
            if s < r and pow(g, s, p) == h % p:
                return s
        gamma = (gamma * inv_gm) % p
    return None


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    curves = discover_10_curves()
    if len(curves) != NUM_CURVES:
        violations += 1

    total_nondeg_ok = 0
    total_nondeg_tests = 0
    total_direct_shift_ok = 0
    total_direct_shift_tests = 0
    total_bilin_ok = 0
    total_bilin_tests = 0
    total_ecdlp_ok = 0
    total_ecdlp_tests = 0

    all_ordinary = True
    all_k_eq_1 = True
    all_order_r_ok = True
    all_nondeg_100 = True
    all_bilin_100 = True
    all_ecdlp_100 = True

    out = {
        "task": "T-8951",
        "seed": SEED,
        "curves_total": len(curves),
        "nondeg_per_curve": NONDEG_PER_CURVE,
        "bilin_per_curve": BILIN_PER_CURVE,
        "ecdlp_per_curve": ECDLP_PER_CURVE,
    }

    print("=== T-8951 Frey-Rueck k = 1 Reduced Tate Pairing MOV Attack ===", file=sys.stderr)
    print(
        "| # | p | a | b | #E(F_p) | t | r | Non-deg | Bilin | MOV ECDLP |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)

    for idx, (p, a, b, N, t, r) in enumerate(curves):
        # Certify curve properties
        disc_ok = ((4 * a * a * a + 27 * b * b) % p != 0)
        ord_ok = (t != 0 and MIN_P <= p <= MAX_P and r >= MIN_R and is_prime(r))
        k1_ok = (N % r == 0 and (p - 1) % r == 0 and (N // r) % r != 0)
        if not (disc_ok and ord_ok):
            all_ordinary = False
            violations += 1
        if not k1_ok:
            all_k_eq_1 = False
            violations += 1

        # Find generator P of E(F_p)[r] and certify unreduced [r]P = O, [r-1]P = -P
        cof = N // r
        P = None
        for _ in range(500):
            cand = random_affine_point(rng, p, a, b)
            P_try = ec_mul(cof, cand, a, p)
            if P_try is not None:
                P = P_try
                break
        order_r_ok = (
            P is not None
            and ec_on_curve(P, a, b, p)
            and ec_mul(r, P, a, p) is None
            and ec_mul(r - 1, P, a, p) == ec_neg(P, p)
        )
        if not order_r_ok:
            all_order_r_ok = False
            violations += 1

        # Sample NONDEG_PER_CURVE distinct random Q in E(F_p) \ rE(F_p)
        # Since v_r(N) = 1, Q not in rE(F_p) <=> [N // r]Q != O.
        q_list = []
        seen_q = set()
        while len(q_list) < NONDEG_PER_CURVE:
            cand = random_affine_point(rng, p, a, b)
            if cand in seen_q:
                continue
            if ec_mul(cof, cand, a, p) is None:
                continue  # cand in rE(F_p)
            seen_q.add(cand)
            q_list.append(cand)

        nondeg_ok = 0
        direct_shift_ok = 0
        for Q in q_list:
            # Verify [N]Q = O unreduced
            if ec_mul(N, Q, a, p) is not None:
                violations += 1
            val, used_direct = reduced_tate(P, Q, r, a, b, p, rng=rng)
            val_shift, _ = reduced_tate(P, Q, r, a, b, p, rng=rng, force_shift=True)
            total_direct_shift_tests += 1
            if val == val_shift:
                direct_shift_ok += 1
                total_direct_shift_ok += 1
            else:
                violations += 1
            total_nondeg_tests += 1
            if val != 1 and pow(val, r, p) == 1:
                nondeg_ok += 1
                total_nondeg_ok += 1
            else:
                violations += 1

        if nondeg_ok != NONDEG_PER_CURVE:
            all_nondeg_100 = False

        # Fix first non-degenerate Q for bilinearity & MOV ECDLP transfer
        Q_base = q_list[0]
        g, _ = reduced_tate(P, Q_base, r, a, b, p, rng=rng)

        # Bilinearity check: t_r([u]P, [v]Q_base) == g^(u*v mod r)
        bilin_ok = 0
        for _ in range(BILIN_PER_CURVE):
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            uP = ec_mul(u, P, a, p)
            vQ = ec_mul(v, Q_base, a, p)
            lhs, _ = reduced_tate(uP, vQ, r, a, b, p, rng=rng)
            rhs = pow(g, (u * v) % r, p)
            total_bilin_tests += 1
            if lhs == rhs:
                bilin_ok += 1
                total_bilin_ok += 1
            else:
                violations += 1
        if bilin_ok != BILIN_PER_CURVE:
            all_bilin_100 = False

        # MOV ECDLP transfer: 20 seeded instances R_i = [s_i]P -> BSGS in mu_r
        ecdlp_ok = 0
        for _ in range(ECDLP_PER_CURVE):
            s_true = rng.randrange(1, r)
            R_pt = ec_mul(s_true, P, a, p)
            h_val, _ = reduced_tate(R_pt, Q_base, r, a, b, p, rng=rng)
            s_rec = bsgs_mu_r(g, h_val, r, p)
            total_ecdlp_tests += 1
            if s_rec == s_true and ec_mul(s_rec, P, a, p) == R_pt:
                ecdlp_ok += 1
                total_ecdlp_ok += 1
            else:
                violations += 1
        if ecdlp_ok != ECDLP_PER_CURVE:
            all_ecdlp_100 = False

        curve_ok = (
            disc_ok and ord_ok and k1_ok and order_r_ok
            and nondeg_ok == NONDEG_PER_CURVE
            and direct_shift_ok == NONDEG_PER_CURVE
            and bilin_ok == BILIN_PER_CURVE
            and ecdlp_ok == ECDLP_PER_CURVE
        )
        out.update({
            f"c{idx}_p": p,
            f"c{idx}_a": a,
            f"c{idx}_b": b,
            f"c{idx}_order": N,
            f"c{idx}_trace": t,
            f"c{idx}_r": r,
            f"c{idx}_nondeg_ok": nondeg_ok,
            f"c{idx}_bilin_ok": bilin_ok,
            f"c{idx}_ecdlp_ok": ecdlp_ok,
            f"c{idx}_ok": curve_ok,
        })
        print(
            f"| {idx + 1} | {p} | {a} | {b} | {N} | {t:+d} | {r} | "
            f"{nondeg_ok}/{NONDEG_PER_CURVE} | {bilin_ok}/{BILIN_PER_CURVE} | "
            f"{ecdlp_ok}/{ECDLP_PER_CURVE} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and len(curves) == NUM_CURVES
        and all_ordinary
        and all_k_eq_1
        and all_order_r_ok
        and all_nondeg_100
        and all_bilin_100
        and all_ecdlp_100
        and total_nondeg_ok == NUM_CURVES * NONDEG_PER_CURVE
        and total_direct_shift_ok == NUM_CURVES * NONDEG_PER_CURVE
        and total_bilin_ok == NUM_CURVES * BILIN_PER_CURVE
        and total_ecdlp_ok == NUM_CURVES * ECDLP_PER_CURVE
    )

    out.update({
        "all_ordinary_ok": all_ordinary,
        "all_k_eq_1_ok": all_k_eq_1,
        "all_order_r_ok": all_order_r_ok,
        "total_nondeg_ok": total_nondeg_ok,
        "total_nondeg_tests": total_nondeg_tests,
        "total_direct_shift_ok": total_direct_shift_ok,
        "total_direct_shift_tests": total_direct_shift_tests,
        "total_bilin_ok": total_bilin_ok,
        "total_bilin_tests": total_bilin_tests,
        "total_ecdlp_ok": total_ecdlp_ok,
        "total_ecdlp_tests": total_ecdlp_tests,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Elapsed: {elapsed:.4f}s | curves={len(curves)} | "
        f"nondeg={total_nondeg_ok}/{total_nondeg_tests} | "
        f"direct_vs_shift={total_direct_shift_ok}/{total_direct_shift_tests} | "
        f"bilin={total_bilin_ok}/{total_bilin_tests} | "
        f"ecdlp={total_ecdlp_ok}/{total_ecdlp_tests} | "
        f"verdict={out['hypothesis_verdict']} | violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
