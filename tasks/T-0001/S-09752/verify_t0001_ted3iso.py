#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-0001 partial formal reduction:
Moody-Shumow (2016) Twisted Edwards 3-Isogenies, Rational Fricke Dual,
Automatic Completeness Preservation, and Lossless Prime-Subgroup ECDLP Transfer.

Discovers 6 complete twisted Edwards curves E_{a,c} / F_p across primes
p in {1009, 1511, 2029, 2503, 3001, 4099} with a square, d non-square,
rational 3-torsion P_3 = (x_3, c), and a prime-order subgroup <P> of order r > 3.

For each curve:
  1. Certifies exact smoothness factorizations (c-1)(c+1)^3 and (c-1)^3(c+1),
     exact square ratio d'/d = (c*(2c+1)/(c+2))^2, and automatic completeness
     of E'_{a,c} (a' square, d' non-square).
  2. Certifies exact rational Fricke involution c_hat = -(c+2)/(2c+1) swapping
     d_src and d_codom.
  3. Exhaustively enumerates all points of E_{a,c}(F_p) and E'_{a,c}(F_p),
     verifying #E = #E', zero exceptions in unified addition, exact order 3 of
     P_3 = (x_3, c), exact kernel ker(phi3) = {(0,1), (+-x_3, c)} of size 3,
     pointwise 4-torsion fixity, exact codomain membership on 100% of points,
     exact Fricke dual composition phi3_hat(phi3(Q)) = [3]Q on 100% of points,
     and 200 seeded homomorphism checks phi3(U+V) = phi3(U) + phi3(V).
  4. Certifies unreduced [r]P = O and [r-1]P = -P on <P> and <phi3(P)>, and
     runs 50 seeded prime-subgroup ECDLP transfers (300 total) verifying
     log_{phi3(P)}(phi3(Q)) == log_P(Q) (mod r) via BSGS plus explicit dual
     inversion [3^-1 mod r] * phi3_hat(phi3(Q)) == Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Algebraic reduction & finite-field verification only; no o(sqrt(r)) claim.
"""
import json
import math
import random
import sys
import time

SEED = 10001
TARGET_PRIMES = (1009, 1511, 2029, 2503, 3001, 4099)
HOM_TRIALS = 200
ECDLP_TRIALS = 50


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


def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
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
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def ed_on_curve(P, a, d, p):
    x, y = P
    return (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0


def ed_neg(P, p):
    return ((-P[0]) % p, P[1])


def ed_add(P, Q, a, d, p):
    """Complete unified twisted Edwards addition (raises on zero denominator)."""
    x1, y1 = P
    x2, y2 = Q
    dx = (d * x1 * x2 * y1 * y2) % p
    d1 = (1 + dx) % p
    d2 = (1 - dx) % p
    if d1 == 0 or d2 == 0:
        return None
    x3 = ((x1 * y2 + y1 * x2) * pow(d1, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(d2, -1, p)) % p
    return (x3, y3)


def ed_mul_unreduced(k, P, a, d, p):
    """Unreduced binary double-and-add on twisted Edwards curve (no k %= r)."""
    res = (0, 1)
    cur = P
    m = k
    while m > 0:
        if m & 1:
            res = ed_add(res, cur, a, d, p)
            if res is None:
                return None
        cur = ed_add(cur, cur, a, d, p)
        if cur is None:
            return None
        m >>= 1
    return res


def phi3_map(P, c, p):
    x, y = P
    y2 = (y * y) % p
    nx = ((c + 2) * x * (y2 - c * c)) % p
    dx = (c * ((2 * c + 1) * y2 - c * (c + 2))) % p
    ny = (y * (y2 + c * (c + 2))) % p
    dy = ((2 * c + 1) * y2 + c * c) % p
    if dx == 0 or dy == 0:
        return None
    return ((nx * pow(dx, -1, p)) % p, (ny * pow(dy, -1, p)) % p)


def phi3_hat_map(P, c, p):
    X, Y = P
    Y2 = (Y * Y) % p
    s = (c + 2) % p
    t = (2 * c + 1) % p
    nx = (-c * X * (t * t * Y2 - s * s)) % p
    dx = (s * (t * Y2 - c * s)) % p
    ny = (Y * (t * t * Y2 - 3 * c * s)) % p
    dy = (s * s - 3 * t * Y2) % p
    if dx == 0 or dy == 0:
        return None
    return ((nx * pow(dx, -1, p)) % p, (ny * pow(dy, -1, p)) % p)


def enumerate_complete_edwards(a, d, p):
    """Exact exhaustive enumeration of all affine points on complete E_{a,d}(F_p)."""
    pts = []
    for x in range(p):
        den = (1 - d * x * x) % p
        if den == 0:
            return None
        y2 = ((1 - a * x * x) * pow(den, -1, p)) % p
        y = sqrt_mod(y2, p)
        if y is None:
            continue
        if y == 0:
            pts.append((x, 0))
        else:
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def largest_prime_factor(n):
    best = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            best = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        best = max(best, n)
    return best


def bsgs_edwards(P, Q, r, a, d, p):
    m = math.isqrt(r) + 1
    table = {}
    cur = (0, 1)
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ed_add(cur, P, a, d, p)
    mP_neg = ed_neg(ed_mul_unreduced(m, P, a, d, p), p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % r
        gamma = ed_add(gamma, mP_neg, a, d, p)
    return None


def find_complete_curve(p):
    """Find first complete twisted Edwards curve E_{a,c}/F_p with a=1,
    d non-square, rational 3-torsion P_3=(x_3, c), and prime subgroup r >= 61."""
    a = 1
    for c in range(2, p - 2):
        if (c + 1) % p == 0 or (c + 2) % p == 0 or (2 * c + 1) % p == 0:
            continue
        d = (a * (2 * c + 1) * pow((pow(c, 3, p) * (c + 2)) % p, -1, p)) % p
        if d == 0 or d == a:
            continue
        if legendre(d, p) != -1:
            continue
        x3_sq = ((-c * (c + 2)) * pow(a, -1, p)) % p
        x3 = sqrt_mod(x3_sq, p)
        if x3 is None or x3 == 0:
            continue
        pts = enumerate_complete_edwards(a, d, p)
        if pts is None:
            continue
        order = len(pts)
        r = largest_prime_factor(order)
        if r >= 61 and r % 3 != 0 and (order // r) % 12 == 0:
            return a, c, d, x3, pts, order, r
    raise RuntimeError(f"No suitable complete twisted Edwards curve found for p={p}")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    out = {
        "task": "T-0001",
        "module": "ECDLP.TwistedEdwards3Iso",
        "seed": SEED,
        "curves_total": len(TARGET_PRIMES),
        "hom_trials_per_curve": HOM_TRIALS,
        "ecdlp_trials_per_curve": ECDLP_TRIALS,
        "total_points_enumerated": 0,
        "total_hom_checks": 0,
        "total_dual_checks": 0,
        "total_ecdlp_transfers": 0,
        "all_completeness_preserved_ok": True,
        "all_fricke_involution_ok": True,
        "all_orders_equal_ok": True,
        "all_kernel_exact_ok": True,
        "all_dual_tripling_ok": True,
        "all_ecdlp_transfers_ok": True,
        "no_sub_sqrt_claim": True,
    }

    print(
        "| idx | p | c | #E=#E' | r | h | complete' | ker=3 | dual=[3] | hom | ECDLP | ok |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---|", file=sys.stderr)

    tot_pts = 0
    tot_hom = 0
    tot_dual = 0
    tot_ecdlp = 0

    for idx, p in enumerate(TARGET_PRIMES):
        if not is_prime(p):
            violations += 1
        a, c, d, x3, pts, order, r = find_complete_curve(p)
        h = order // r
        s = (c + 2) % p
        t = (2 * c + 1) % p
        dp = (a * pow(t, 3, p) * pow((c * pow(s, 3, p)) % p, -1, p)) % p

        # 1. Algebraic factorizations, completeness preservation, and Fricke involution
        smooth_src_ok = (pow(c, 3, p) * s - t) % p == ((c - 1) * pow(c + 1, 3, p)) % p
        smooth_cod_ok = (c * pow(s, 3, p) - pow(t, 3, p)) % p == (pow(c - 1, 3, p) * (c + 1)) % p
        u_scale = (c * t * pow(s, -1, p)) % p
        sq_ratio_ok = dp == (d * u_scale * u_scale) % p
        comp_ok = (legendre(a, p) == 1 and legendre(d, p) == -1 and legendre(dp, p) == -1)

        chat = ((-s) * pow(t, -1, p)) % p
        chat_inv = ((-(chat + 2)) * pow((2 * chat + 1) % p, -1, p)) % p
        d_fricke = (a * (2 * chat + 1) * pow((pow(chat, 3, p) * (chat + 2)) % p, -1, p)) % p
        fricke_ok = (chat_inv == c and d_fricke == dp)

        if not (smooth_src_ok and smooth_cod_ok and sq_ratio_ok and comp_ok):
            out["all_completeness_preserved_ok"] = False
            violations += 1
        if not fricke_ok:
            out["all_fricke_involution_ok"] = False
            violations += 1

        # 2. Codomain enumeration & exact group order equality
        pts_cod = enumerate_complete_edwards(a, dp, p)
        orders_eq = (pts_cod is not None and len(pts_cod) == order)
        if not orders_eq:
            out["all_orders_equal_ok"] = False
            violations += 1

        # 3. Torsion P_3 = (x3, c) exact order 3 & 4-torsion pointwise fixity
        P3 = (x3, c)
        mP3 = ed_neg(P3, p)
        t3_ok = (
            ed_on_curve(P3, a, d, p)
            and ed_add(P3, P3, a, d, p) == mP3
            and ed_mul_unreduced(3, P3, a, d, p) == (0, 1)
        )
        t4_ok = (
            phi3_map((1, 0), c, p) == (1, 0)
            and phi3_map((p - 1, 0), c, p) == (p - 1, 0)
            and phi3_map((0, p - 1), c, p) == (0, p - 1)
            and phi3_map((0, 1), c, p) == (0, 1)
        )
        if not (t3_ok and t4_ok):
            violations += 1

        # 4. Exhaustive curve preservation, kernel, and Fricke dual [3]P check
        expected_ker = {(0, 1), P3, mP3}
        actual_ker = set()
        img_on_curve = 0
        dual_ok_cnt = 0
        for Q in pts:
            Q_img = phi3_map(Q, c, p)
            if Q_img is None or not ed_on_curve(Q_img, a, dp, p):
                violations += 1
                continue
            img_on_curve += 1
            if Q_img == (0, 1):
                actual_ker.add(Q)
            Q_back = phi3_hat_map(Q_img, c, p)
            Q_tri = ed_mul_unreduced(3, Q, a, d, p)
            if Q_back == Q_tri:
                dual_ok_cnt += 1
            else:
                violations += 1

        ker_ok = (actual_ker == expected_ker)
        dual_all_ok = (dual_ok_cnt == order and img_on_curve == order)
        if not ker_ok:
            out["all_kernel_exact_ok"] = False
            violations += 1
        if not dual_all_ok:
            out["all_dual_tripling_ok"] = False
            violations += 1

        # 5. Seeded homomorphism checks
        hom_ok = 0
        for _ in range(HOM_TRIALS):
            U = pts[rng.randrange(order)]
            V = pts[rng.randrange(order)]
            UV = ed_add(U, V, a, d, p)
            fU = phi3_map(U, c, p)
            fV = phi3_map(V, c, p)
            fUV = phi3_map(UV, c, p)
            if fUV == ed_add(fU, fV, a, dp, p):
                hom_ok += 1
            else:
                violations += 1

        # 6. Prime-order subgroup <P> (unreduced [r]P=O, [r-1]P=-P) & 50 ECDLP transfers
        G_sub = None
        for Q in pts:
            cand = ed_mul_unreduced(h, Q, a, d, p)
            if cand != (0, 1):
                G_sub = cand
                break
        if G_sub is None:
            violations += 1
            continue
        rG_ok = (
            ed_mul_unreduced(r, G_sub, a, d, p) == (0, 1)
            and ed_mul_unreduced(r - 1, G_sub, a, d, p) == ed_neg(G_sub, p)
        )
        G_img = phi3_map(G_sub, c, p)
        rG_img_ok = (
            G_img != (0, 1)
            and ed_mul_unreduced(r, G_img, a, dp, p) == (0, 1)
            and ed_mul_unreduced(r - 1, G_img, a, dp, p) == ed_neg(G_img, p)
        )
        if not (rG_ok and rG_img_ok):
            violations += 1

        inv3 = pow(3, -1, r)
        ecdlp_ok = 0
        for _ in range(ECDLP_TRIALS):
            k = rng.randrange(1, r)
            Q_src = ed_mul_unreduced(k, G_sub, a, d, p)
            Q_dst = phi3_map(Q_src, c, p)
            k_src = bsgs_edwards(G_sub, Q_src, r, a, d, p)
            k_dst = bsgs_edwards(G_img, Q_dst, r, a, dp, p)
            Q_rec = ed_mul_unreduced(inv3, phi3_hat_map(Q_dst, c, p), a, d, p)
            if k_src == k and k_dst == k and Q_rec == Q_src:
                ecdlp_ok += 1
            else:
                violations += 1
        if ecdlp_ok != ECDLP_TRIALS:
            out["all_ecdlp_transfers_ok"] = False

        tot_pts += order
        tot_hom += hom_ok
        tot_dual += dual_ok_cnt
        tot_ecdlp += ecdlp_ok

        curve_ok = (
            smooth_src_ok and smooth_cod_ok and sq_ratio_ok and comp_ok
            and fricke_ok and orders_eq and t3_ok and t4_ok and ker_ok
            and dual_all_ok and hom_ok == HOM_TRIALS and rG_ok and rG_img_ok
            and ecdlp_ok == ECDLP_TRIALS
        )
        out.update({
            f"c{idx}_p": p,
            f"c{idx}_c": c,
            f"c{idx}_d": d,
            f"c{idx}_dp": dp,
            f"c{idx}_order": order,
            f"c{idx}_r": r,
            f"c{idx}_h": h,
            f"c{idx}_complete_ok": comp_ok,
            f"c{idx}_ker_size": len(actual_ker),
            f"c{idx}_dual_ok": dual_ok_cnt,
            f"c{idx}_hom_ok": hom_ok,
            f"c{idx}_ecdlp_ok": ecdlp_ok,
            f"c{idx}_ok": curve_ok,
        })
        print(
            f"| {idx} | {p} | {c} | {order} | {r} | {h} | {comp_ok} | "
            f"{len(actual_ker)} | {dual_ok_cnt}/{order} | {hom_ok}/{HOM_TRIALS} | "
            f"{ecdlp_ok}/{ECDLP_TRIALS} | {curve_ok} |",
            file=sys.stderr,
        )

    out["total_points_enumerated"] = tot_pts
    out["total_hom_checks"] = tot_hom
    out["total_dual_checks"] = tot_dual
    out["total_ecdlp_transfers"] = tot_ecdlp
    all_ok = (
        violations == 0
        and out["all_completeness_preserved_ok"]
        and out["all_fricke_involution_ok"]
        and out["all_orders_equal_ok"]
        and out["all_kernel_exact_ok"]
        and out["all_dual_tripling_ok"]
        and out["all_ecdlp_transfers_ok"]
    )
    out["violations"] = violations
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-0001 TwistedEdwards3Iso verification in {elapsed:.3f}s; "
        f"curves={len(TARGET_PRIMES)}, pts={tot_pts}, dual={tot_dual}, "
        f"hom={tot_hom}, ecdlp={tot_ecdlp}, violations={violations}, ok={all_ok}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
