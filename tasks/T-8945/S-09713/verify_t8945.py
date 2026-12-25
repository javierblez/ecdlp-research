#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8945:
Shanks-Mestre Hasse-interval point counting with mod-2 & mod-3 torsion sieve
over p = 2^31 - 1 = 2147483647 across 30 seeded random curves y^2 = x^3 + a*x + b.
"""

import json
import math
import random
import sys
import time

SEED = 8945
P_MOD = (1 << 31) - 1  # 2147483647 (Mersenne prime, p == 3 mod 4)
HASSE_H = math.isqrt(4 * P_MOD)  # floor(2*sqrt(p)) = 92681
HASSE_LO = P_MOD + 1 - HASSE_H
HASSE_HI = P_MOD + 1 + HASSE_H
N_CURVES = 30
VERIFY_PTS_PER_CURVE = 10


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    lim = math.isqrt(n)
    while d <= lim:
        if n % d == 0:
            return False
        d += 2
    return True


# --- Polynomial arithmetic over F_p (list of coeffs low-to-high) ---

def poly_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mod_sub(a, b, p: int):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        res[i] = (va - vb) % p
    return poly_trim(res)


def poly_mul(a, b, p: int):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res)


def poly_divmod(a, b, p: int):
    a = list(a)
    poly_trim(a)
    b = list(b)
    poly_trim(b)
    if not b:
        raise ZeroDivisionError("polynomial division by zero")
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, p)
    if len(a) - 1 < db:
        return [], a
    q = [0] * (len(a) - db)
    while len(a) - 1 >= db:
        deg_diff = len(a) - 1 - db
        coeff = (a[-1] * inv_lb) % p
        q[deg_diff] = coeff
        for i in range(db + 1):
            a[deg_diff + i] = (a[deg_diff + i] - coeff * b[i]) % p
        poly_trim(a)
    return poly_trim(q), a


def poly_mod(a, m, p: int):
    _, r = poly_divmod(a, m, p)
    return r


def poly_gcd(a, b, p: int):
    a = list(a)
    b = list(b)
    poly_trim(a)
    poly_trim(b)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv_l = pow(a[-1], -1, p)
        a = [(c * inv_l) % p for c in a]
    return a


def poly_powmod(base, exp: int, mod_poly, p: int):
    res = [1]
    cur = poly_mod(base, mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, cur, p), mod_poly, p)
        cur = poly_mod(poly_mul(cur, cur, p), mod_poly, p)
        e >>= 1
    return res


def poly_roots_fp(f, p: int, rng: random.Random):
    """Return all distinct F_p roots of polynomial f via gcd(x^p - x, f) + Cantor-Zassenhaus."""
    f = poly_trim([c % p for c in f])
    if not f:
        return []
    xp = poly_powmod([0, 1], p, f, p)
    xpx = poly_mod_sub(xp, [0, 1], p)
    g = poly_gcd(f, xpx, p)
    roots = []
    if len(g) <= 1:
        return roots
    # Check x = 0 explicitly so Cantor-Zassenhaus operates on nonzero roots if needed
    stack = [g]
    while stack:
        h = stack.pop()
        deg = len(h) - 1
        if deg <= 0:
            continue
        if deg == 1:
            roots.append((-h[0] * pow(h[1], -1, p)) % p)
            continue
        # Cantor-Zassenhaus split over odd prime p: gcd((x + c)^((p-1)/2) - 1, h)
        while True:
            c = rng.randrange(p)
            pw = poly_powmod([c, 1], (p - 1) // 2, h, p)
            pw_m1 = poly_mod_sub(pw, [1], p)
            d = poly_gcd(h, pw_m1, p)
            dd = len(d) - 1
            if 0 < dd < deg:
                q, _ = poly_divmod(h, d, p)
                stack.append(d)
                stack.append(q)
                break
    roots.sort()
    return roots


def torsion_sieve_mod2_mod3(a: int, b: int, p: int, rng: random.Random):
    """Determine (#E mod 2) from deg gcd(x^p - x, x^3 + ax + b) and
    whether 3 | #E from F_p-roots of psi_3(x) = 3x^4 + 6ax^2 + 12bx - a^2
    lifting to y in F_p (i.e., x^3 + ax + b is a quadratic residue).
    """
    f_cubic = [b % p, a % p, 0, 1]
    xp_f = poly_powmod([0, 1], p, f_cubic, p)
    g2 = poly_gcd(f_cubic, poly_mod_sub(xp_f, [0, 1], p), p)
    deg_g2 = len(g2) - 1
    mod2 = 0 if deg_g2 >= 1 else 1

    psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]
    psi3_roots = poly_roots_fp(psi3, p, rng)
    exp_leg = (p - 1) // 2
    has_3_torsion = False
    for x0 in psi3_roots:
        rhs = (pow(x0, 3, p) + a * x0 + b) % p
        if rhs == 0 or pow(rhs, exp_leg, p) == 1:
            has_3_torsion = True
            break
    return mod2, has_3_torsion, deg_g2, len(psi3_roots)


# --- Elliptic curve arithmetic with explicit op counter ---

class ECCurve:
    def __init__(self, a: int, b: int, p: int):
        self.a = a % p
        self.b = b % p
        self.p = p
        self.ops = 0

    def reset_ops(self):
        self.ops = 0

    def is_on_curve(self, pt) -> bool:
        if pt is None:
            return True
        x, y = pt
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def neg(self, pt):
        if pt is None:
            return None
        return (pt[0], (-pt[1]) % self.p)

    def add(self, p1, p2, count: bool = True):
        if p1 is None:
            return p2
        if p2 is None:
            return p1
        if count:
            self.ops += 1
        p = self.p
        x1, y1 = p1
        x2, y2 = p2
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul_unreduced(self, k: int, pt, count: bool = True):
        """Unreduced binary double-and-add (never reduces k modulo order)."""
        if pt is None or k == 0:
            return None
        if k < 0:
            pt = self.neg(pt)
            k = -k
        res = None
        cur = pt
        n = k
        while n > 0:
            if n & 1:
                res = self.add(res, cur, count=count)
            n >>= 1
            if n > 0:
                cur = self.add(cur, cur, count=count)
        return res

    def random_point(self, rng: random.Random):
        """Deterministic random point on E(F_p) (p == 3 mod 4)."""
        p = self.p
        exp = (p + 1) // 4
        while True:
            x = rng.randrange(p)
            rhs = (pow(x, 3, p) + self.a * x + self.b) % p
            if rhs == 0:
                return (x, 0)
            y = pow(rhs, exp, p)
            if (y * y) % p == rhs:
                if rng.getrandbits(1):
                    y = p - y
                return (x, y)


def factor_int(n: int) -> dict:
    """Exact factorization of positive integer n (n <= 2^32, fast trial division)."""
    fac = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def exact_point_order(curve: ECCurve, pt, multiple: int) -> int:
    """Reduce multiple M (with [M]pt = O) to exact ord(pt) by dividing prime factors."""
    ord_p = multiple
    for q in factor_int(multiple):
        while ord_p % q == 0 and curve.mul_unreduced(ord_p // q, pt, count=False) is None:
            ord_p //= q
    return ord_p


def bsgs_find_multiple(curve: ECCurve, pt, stride: int, allowed_mod_s):
    """Centered Shanks-Mestre BSGS searching N = C + t in [HASSE_LO, HASSE_HI]
    with N % stride in allowed_mod_s and [N]pt = O.
    Returns (candidate_N, bsgs_loop_ops, total_ops_including_setup).
    """
    center = curve.p + 1
    k_res = len(allowed_mod_s)
    # Allowed offsets t = N - C mod stride
    t_allowed = sorted({(r_cls - center) % stride for r_cls in allowed_mod_s})
    # Write t = q * G_step - b with b in [0, G_step - 1] and (-b) mod stride in t_allowed
    b_residues = sorted({(-tr) % stride for tr in t_allowed})

    # Balanced BSGS block parameter B: baby ops = k_res * B, max giant ops = 2*H / (stride * B)
    b_blocks = max(1, math.isqrt(HASSE_H // (stride * k_res)) + 1)
    g_step = stride * b_blocks

    curve.reset_ops()

    # Setup: [stride]P, [g_step]P, [center]P
    step_s_pt = curve.mul_unreduced(stride, pt, count=True) if stride > 1 else pt
    g_step_pt = curve.mul_unreduced(g_step, pt, count=True)
    neg_g_step_pt = curve.neg(g_step_pt)
    q0_pt = curve.mul_unreduced(center, pt, count=True)
    setup_ops = curve.ops

    # Baby steps: store [b]P -> b for all b = r_b + j*stride (j = 0..b_blocks-1)
    baby = {}
    for r_b in b_residues:
        cur = curve.mul_unreduced(r_b, pt, count=True)
        for j in range(b_blocks):
            b_val = r_b + j * stride
            if cur not in baby:
                baby[cur] = b_val
            if j + 1 < b_blocks:
                cur = curve.add(cur, step_s_pt, count=True)

    # Giant steps outward from q = 0, +1, -1, +2, -2, ...
    max_q = (HASSE_H + g_step) // g_step + 1

    # Check q = 0
    if q0_pt in baby:
        n_cand = center - baby[q0_pt]
        if HASSE_LO <= n_cand <= HASSE_HI and (n_cand % stride) in allowed_mod_s:
            return n_cand, curve.ops - setup_ops, curve.ops

    pos_pt = q0_pt
    neg_pt = q0_pt
    for q in range(1, max_q + 1):
        pos_pt = curve.add(pos_pt, g_step_pt, count=True)
        if pos_pt in baby:
            n_cand = center + q * g_step - baby[pos_pt]
            if HASSE_LO <= n_cand <= HASSE_HI and (n_cand % stride) in allowed_mod_s:
                return n_cand, curve.ops - setup_ops, curve.ops

        neg_pt = curve.add(neg_pt, neg_g_step_pt, count=True)
        if neg_pt in baby:
            n_cand = center - q * g_step - baby[neg_pt]
            if HASSE_LO <= n_cand <= HASSE_HI and (n_cand % stride) in allowed_mod_s:
                return n_cand, curve.ops - setup_ops, curve.ops

    raise RuntimeError("No multiple found in Hasse interval")


def shanks_mestre_order(a: int, b: int, p: int, pts_e, pts_twist, stride: int, allowed_mod_s):
    """Full Shanks-Mestre order computation using shared point lists pts_e (on E)
    and pts_twist (on quadratic twist E^t: y^2 = x^3 + a*d^2*x + b*d^3 with d=-1).
    """
    curve_e = ECCurve(a, b, p)
    # Quadratic twist by d = -1 (non-square since p == 3 mod 4): y^2 = x^3 + a*x - b
    curve_t = ECCurve(a, (-b) % p, p)

    bsgs_ops_total = 0
    all_ops_total = 0

    lcm_e = 1
    lcm_t = 1
    idx_e = 0
    idx_t = 0

    # Allowed set on twist: #E^t = 2(p+1) - #E
    twist_allowed = sorted({(2 * (p + 1) - r_cls) % stride for r_cls in allowed_mod_s})

    while True:
        # Step on E
        pt = pts_e[idx_e]
        idx_e += 1
        m_e, b_ops, t_ops = bsgs_find_multiple(curve_e, pt, stride, allowed_mod_s)
        bsgs_ops_total += b_ops
        all_ops_total += t_ops
        ord_pt = exact_point_order(curve_e, pt, m_e)
        lcm_e = math.lcm(lcm_e, ord_pt)

        # Check how many candidates in [HASSE_LO, HASSE_HI] satisfy all constraints
        first_e = ((HASSE_LO + lcm_e - 1) // lcm_e) * lcm_e
        cands = [
            n
            for n in range(first_e, HASSE_HI + 1, lcm_e)
            if (n % stride) in allowed_mod_s and (2 * (p + 1) - n) % lcm_t == 0
        ]
        if len(cands) == 1:
            return cands[0], bsgs_ops_total, all_ops_total, idx_e + idx_t

        # If E alone didn't uniquely pin down order, also refine on quadratic twist E^t
        pt_t = pts_twist[idx_t]
        idx_t += 1
        m_t, b_ops_t, t_ops_t = bsgs_find_multiple(curve_t, pt_t, stride, twist_allowed)
        bsgs_ops_total += b_ops_t
        all_ops_total += t_ops_t
        ord_pt_t = exact_point_order(curve_t, pt_t, m_t)
        lcm_t = math.lcm(lcm_t, ord_pt_t)

        cands = [
            n
            for n in range(first_e, HASSE_HI + 1, lcm_e)
            if (n % stride) in allowed_mod_s and (2 * (p + 1) - n) % lcm_t == 0
        ]
        if len(cands) == 1:
            return cands[0], bsgs_ops_total, all_ops_total, idx_e + idx_t


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime_trial(P_MOD)
    p_formula = (P_MOD == (1 << 31) - 1)
    if not (p_prime and p_formula):
        violations += 1

    rng = random.Random(SEED)
    curves_ab = []
    while len(curves_ab) < N_CURVES:
        a = rng.randrange(1, P_MOD)
        b = rng.randrange(1, P_MOD)
        disc = (4 * pow(a, 3, P_MOD) + 27 * pow(b, 2, P_MOD)) % P_MOD
        if disc != 0:
            curves_ab.append((a, b))

    unsieved_bsgs_ops = []
    sieved_bsgs_ops = []
    unsieved_total_ops = []
    sieved_total_ops = []
    unsieved_wall = 0.0
    sieved_wall = 0.0

    order_matches = 0
    sieve_mod2_matches = 0
    sieve_div3_matches = 0
    pts_annihilated = 0
    pts_checked = 0
    div3_count = 0
    non_div3_count = 0
    even_count = 0
    odd_count = 0
    div3_speedups = []
    non_div3_speedups = []

    print(
        "| idx | a | b | #E | mod2 | 3|#E | unsieved_bsgs | sieved_bsgs | ratio | pts_ok |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|", file=sys.stderr)

    for idx, (a, b) in enumerate(curves_ab):
        crng = random.Random(SEED * 1000 + idx)
        ce = ECCurve(a, b, P_MOD)
        ct = ECCurve(a, (-b) % P_MOD, P_MOD)
        pts_e = [ce.random_point(crng) for _ in range(8)]
        pts_t = [ct.random_point(crng) for _ in range(8)]
        verify_pts = [ce.random_point(crng) for _ in range(VERIFY_PTS_PER_CURVE)]

        # 1. Unsieved Shanks-Mestre BSGS (stride = 1, allowed = {0})
        tu0 = time.perf_counter()
        ord_u, b_u, tot_u, _ = shanks_mestre_order(a, b, P_MOD, pts_e, pts_t, 1, (0,))
        unsieved_wall += time.perf_counter() - tu0

        # 2. Torsion-sieved Shanks-Mestre BSGS (mod 2 & 3-divisibility)
        ts0 = time.perf_counter()
        sieve_rng = random.Random(SEED * 10000 + idx)
        mod2, has_3, deg_g2, n_psi3_roots = torsion_sieve_mod2_mod3(a, b, P_MOD, sieve_rng)
        if has_3:
            allowed = (0,) if mod2 == 0 else (3,)
        else:
            allowed = (2, 4) if mod2 == 0 else (1, 5)
        ord_s, b_s, tot_s, _ = shanks_mestre_order(a, b, P_MOD, pts_e, pts_t, 6, allowed)
        sieved_wall += time.perf_counter() - ts0

        if ord_u == ord_s and HASSE_LO <= ord_u <= HASSE_HI:
            order_matches += 1
        else:
            violations += 1

        if ord_u % 2 == mod2:
            sieve_mod2_matches += 1
        else:
            violations += 1

        if (ord_u % 3 == 0) == has_3:
            sieve_div3_matches += 1
        else:
            violations += 1

        if mod2 == 0:
            even_count += 1
        else:
            odd_count += 1

        # Verify [#E]P = O on 10 random points per curve using unreduced scalar mul
        c_pts_ok = 0
        for vp in verify_pts:
            pts_checked += 1
            if ce.is_on_curve(vp) and ce.mul_unreduced(ord_s, vp, count=False) is None:
                c_pts_ok += 1
                pts_annihilated += 1
            else:
                violations += 1

        unsieved_bsgs_ops.append(b_u)
        sieved_bsgs_ops.append(b_s)
        unsieved_total_ops.append(tot_u)
        sieved_total_ops.append(tot_s)

        c_ratio = b_u / b_s
        if has_3:
            div3_count += 1
            div3_speedups.append(c_ratio)
        else:
            non_div3_count += 1
            non_div3_speedups.append(c_ratio)

        print(
            f"| {idx} | {a} | {b} | {ord_s} | {mod2} | {has_3} | "
            f"{b_u} | {b_s} | {c_ratio:.3f}x | {c_pts_ok}/{VERIFY_PTS_PER_CURVE} |",
            file=sys.stderr,
        )

    mean_u_bsgs = sum(unsieved_bsgs_ops) / N_CURVES
    mean_s_bsgs = sum(sieved_bsgs_ops) / N_CURVES
    bsgs_speedup = mean_u_bsgs / mean_s_bsgs

    mean_u_tot = sum(unsieved_total_ops) / N_CURVES
    mean_s_tot = sum(sieved_total_ops) / N_CURVES
    total_op_speedup = mean_u_tot / mean_s_tot

    wall_speedup = unsieved_wall / sieved_wall if sieved_wall > 0 else 0.0

    mean_div3_sp = sum(div3_speedups) / len(div3_speedups) if div3_speedups else 0.0
    mean_non_div3_sp = (
        sum(non_div3_speedups) / len(non_div3_speedups) if non_div3_speedups else 0.0
    )

    bsgs_speedup_ok = bsgs_speedup >= 1.50
    total_op_speedup_ok = total_op_speedup >= 1.50
    all_orders_match = (order_matches == N_CURVES)
    all_pts_ok = (pts_annihilated == pts_checked and pts_checked == N_CURVES * VERIFY_PTS_PER_CURVE)
    supported = (
        violations == 0
        and p_prime
        and p_formula
        and bsgs_speedup_ok
        and total_op_speedup_ok
        and all_orders_match
        and all_pts_ok
        and sieve_mod2_matches == N_CURVES
        and sieve_div3_matches == N_CURVES
    )

    out = {
        "task_id": "T-8945",
        "seed": SEED,
        "p": P_MOD,
        "p_prime_ok": p_prime,
        "p_formula_ok": p_formula,
        "hasse_h": HASSE_H,
        "n_curves": N_CURVES,
        "verify_pts_per_curve": VERIFY_PTS_PER_CURVE,
        "order_matches": order_matches,
        "all_orders_match_ok": all_orders_match,
        "sieve_mod2_matches": sieve_mod2_matches,
        "sieve_div3_matches": sieve_div3_matches,
        "pts_checked": pts_checked,
        "pts_annihilated_ok": pts_annihilated,
        "even_order_curves": even_count,
        "odd_order_curves": odd_count,
        "div3_order_curves": div3_count,
        "non_div3_order_curves": non_div3_count,
        "unsieved_bsgs_ops_sum": sum(unsieved_bsgs_ops),
        "sieved_bsgs_ops_sum": sum(sieved_bsgs_ops),
        "unsieved_bsgs_ops_mean": round(mean_u_bsgs, 4),
        "sieved_bsgs_ops_mean": round(mean_s_bsgs, 4),
        "bsgs_op_speedup": round(bsgs_speedup, 6),
        "bsgs_speedup_ge_1p50_ok": bsgs_speedup_ok,
        "unsieved_total_ops_mean": round(mean_u_tot, 4),
        "sieved_total_ops_mean": round(mean_s_tot, 4),
        "total_op_speedup": round(total_op_speedup, 6),
        "total_op_speedup_ge_1p50_ok": total_op_speedup_ok,
        "div3_mean_bsgs_speedup": round(mean_div3_sp, 6),
        "non_div3_mean_bsgs_speedup": round(mean_non_div3_sp, 6),
        "min_curve_bsgs_speedup": round(
            min(u / s for u, s in zip(unsieved_bsgs_ops, sieved_bsgs_ops)), 6
        ),
        "max_curve_bsgs_speedup": round(
            max(u / s for u, s in zip(unsieved_bsgs_ops, sieved_bsgs_ops)), 6
        ),
        "hypothesis_verdict": "verified" if supported else "falsified",
        "violations": violations,
        "all_passed": supported,
        "no_security_claim": True,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[T-8945] orders={order_matches}/{N_CURVES} pts={pts_annihilated}/{pts_checked} "
        f"bsgs_ops={mean_u_bsgs:.2f}->{mean_s_bsgs:.2f} ({bsgs_speedup:.4f}x) "
        f"total_ops={mean_u_tot:.2f}->{mean_s_tot:.2f} ({total_op_speedup:.4f}x) "
        f"wall={unsieved_wall:.4f}s->{sieved_wall:.4f}s ({wall_speedup:.2f}x) "
        f"verdict={out['hypothesis_verdict']} violations={violations} elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
