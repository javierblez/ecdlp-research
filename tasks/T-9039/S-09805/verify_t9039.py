#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9039:
Velu 5-isogeny homomorphism, kernel annihilation, and Tate order invariance
across 15 explicit prime-field curves with a rational order-5 point.

For each explicit curve E/F_p : y^2 = x^3 + a*x + b (p in [1009, 5000])
with supplied rational point P5 of exact order 5:
  - certifies p prime, curve nonsingular, P5 on curve, [5]P5 = O and
    P5 != O, and computes the cyclic kernel {O, +-P5, +-2P5};
  - builds the Velu 5-isogeny by summing over the two abscissas
    x(P5), x(2P5) with pair multiplicity 2:
        t_Q = 3*x_Q^2 + a, u_Q = 2*y_Q^2, w_Q = u_Q + x_Q*t_Q,
        a' = a - 5 * sum_{Q in K\\{0}} t_Q,
        b' = b - 7 * sum_{Q in K\\{0}} w_Q;
  - verifies all non-kernel points map onto E' and the kernel is exactly
    {O, +-P5, +-2P5} (exact annihilation);
  - verifies phi(P+Q) = phi(P)+phi(Q) on 50 seeded random pairs per curve
    (750/750 total);
  - verifies #E'(F_p) = #E(F_p) on all 15 curves by direct Legendre
    point counting and verifies #E(F_p) equals exhaustive point count.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 9039
NUM_CURVES = 15
PAIRS_PER_CURVE = 50

# (p, a, b, actual order N, P5=(x,y)): 15 distinct primes in [1009, 1093].
CURVES = (
    (1009, 1, 3, 1060, (483, 964)),
    (1013, 1, 2, 1020, (759, 441)),
    (1019, 0, 1, 1020, (542, 763)),
    (1021, 1, 3, 1035, (119, 440)),
    (1031, 1, 6, 995, (540, 577)),
    (1033, 1, 5, 990, (216, 552)),
    (1039, 1, 2, 1000, (245, 842)),
    (1049, 0, 1, 1050, (99, 1017)),
    (1051, 1, 3, 1070, (523, 840)),
    (1061, 1, 1, 1055, (964, 791)),
    (1063, 1, 4, 1110, (637, 789)),
    (1069, 1, 8, 1045, (917, 736)),
    (1087, 1, 4, 1150, (90, 669)),
    (1091, 1, 2, 1140, (640, 499)),
    (1093, 1, 2, 1080, (106, 489)),
)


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


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p, a):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        m >>= 1
    return R


def enumerate_affine(p, a, b, sq):
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sq[rhs]
        if y is None:
            continue
        ylo = min(y, p - y)
        pts.append((x, ylo))
        if ylo != 0:
            pts.append((x, p - ylo))
    return pts


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def velu5_params(p, a, b, P5):
    P2 = ec_add(P5, P5, p, a)
    xs = (P5[0], P2[0])
    sum_t = 0
    sum_w = 0
    # Each abscissa represents two kernel points +-Q with the same t_Q,w_Q.
    for xq in xs:
        tq = (3 * xq * xq + a) % p
        y2 = (pow(xq, 3, p) + a * xq + b) % p
        uq = (2 * y2) % p
        wq = (uq + xq * tq) % p
        sum_t = (sum_t + 2 * tq) % p
        sum_w = (sum_w + 2 * wq) % p
    ap = (a - 5 * sum_t) % p
    bp = (b - 7 * sum_w) % p
    return ap, bp, P2


def velu5_map(P, p, a, kernel, kernel_set):
    if P is None:
        return None
    if P in kernel_set:
        return None
    x, y = P
    X = x
    Y = y
    for Q in kernel:
        PQ = ec_add(P, Q, p, a)
        if PQ is None:
            return None
        X = (X + PQ[0] - Q[0]) % p
        Y = (Y + PQ[1] - Q[1]) % p
    return (X, Y)


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task": "T-9039",
        "seed": SEED,
        "curves_total": NUM_CURVES,
        "pairs_per_curve": PAIRS_PER_CURVE,
        "total_pairs": NUM_CURVES * PAIRS_PER_CURVE,
        "all_prime_ok": True,
        "all_nonsingular_ok": True,
        "all_p5_exact_order5_ok": True,
        "all_order_equal_ok": True,
        "all_image_on_codomain_ok": True,
        "all_kernel_exact_ok": True,
        "all_hom_ok": True,
        "total_points_checked": 0,
        "total_hom_pairs_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | p | a | b | a' | b' | #E=#E' | points | hom ok | verdict |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )

    for ci, (p, a, b, expected_n, P5) in enumerate(CURVES):
        prime_ok = is_prime(p)
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        nonsing_ok = (disc != 0)
        p5_on = on_curve(P5, p, a, b) and P5 != (0, 0)
        P5_5 = ec_mul_unreduced(5, P5, p, a)
        P5_1 = ec_mul_unreduced(1, P5, p, a)
        p5_order_ok = (P5_5 is None and P5_1 is not None)
        P2 = ec_add(P5, P5, p, a)
        P3 = ec_neg(P2, p)
        P4 = ec_neg(P5, p)
        kernel = [P5, P2, P3, P4]
        kernel_set = set(kernel)
        kernel_ok = (
            len(kernel_set) == 4
            and P2 is not None and P3 is not None and P4 is not None
            and None not in kernel_set
        )
        ap, bp, _ = velu5_params(p, a, b, P5)
        disc_p = (4 * pow(ap, 3, p) + 27 * bp * bp) % p
        codomain_nonsing_ok = (disc_p != 0)

        leg = legendre_table(p)
        # Direct Legendre point counts for E and E'.
        n_src = p + 1 + sum(leg[(pow(x, 3, p) + a * x + b) % p]
                             for x in range(p))
        n_dst = p + 1 + sum(leg[(pow(x, 3, p) + ap * x + bp) % p]
                             for x in range(p))
        sq = sqrt_table(p)
        pts = enumerate_affine(p, a, b, sq)
        all_pts = [None] + pts
        points_ok = (len(all_pts) == n_src and n_src == expected_n)
        order_ok = (n_src == n_dst and codomain_nonsing_ok)

        image_ok = True
        mapped_none = {None}
        for P in all_pts:
            Q = velu5_map(P, p, a, kernel, kernel_set)
            if Q is None:
                mapped_none.add(P)
            elif not on_curve(Q, p, ap, bp):
                image_ok = False
        kernel_exact_ok = (mapped_none == ({None} | kernel_set))

        rng = random.Random(SEED * 100000 + ci * 1000 + p)
        non_kernel_pts = [P for P in all_pts if P not in kernel_set]
        hom_ok_count = 0
        for _ in range(PAIRS_PER_CURVE):
            P = non_kernel_pts[rng.randrange(len(non_kernel_pts))]
            Q = non_kernel_pts[rng.randrange(len(non_kernel_pts))]
            lhs = velu5_map(ec_add(P, Q, p, a), p, a, kernel, kernel_set)
            rhs = ec_add(velu5_map(P, p, a, kernel, kernel_set),
                         velu5_map(Q, p, a, kernel, kernel_set), p, ap)
            if lhs == rhs:
                hom_ok_count += 1
            else:
                violations += 1
        hom_ok = (hom_ok_count == PAIRS_PER_CURVE)

        local_ok = (
            prime_ok and nonsing_ok and p5_on and p5_order_ok
            and kernel_ok and points_ok and order_ok and image_ok
            and kernel_exact_ok and hom_ok
        )
        if not prime_ok:
            out["all_prime_ok"] = False
            violations += 1
        if not (nonsing_ok and codomain_nonsing_ok):
            out["all_nonsingular_ok"] = False
            violations += 1
        if not (p5_on and p5_order_ok and kernel_ok):
            out["all_p5_exact_order5_ok"] = False
            violations += 1
        if not (points_ok and order_ok):
            out["all_order_equal_ok"] = False
            violations += 1
        if not image_ok:
            out["all_image_on_codomain_ok"] = False
            violations += 1
        if not kernel_exact_ok:
            out["all_kernel_exact_ok"] = False
            violations += 1
        if not hom_ok:
            out["all_hom_ok"] = False
            violations += 1

        out["total_points_checked"] += len(all_pts)
        out["total_hom_pairs_ok"] += hom_ok_count
        out.update({
            f"p{ci}": p,
            f"a{ci}": a,
            f"b{ci}": b,
            f"ap{ci}": ap,
            f"bp{ci}": bp,
            f"order{ci}": n_src,
            f"order_p{ci}": n_dst,
            f"points{ci}": len(all_pts),
            f"kernel_size{ci}": len(mapped_none - {None}) + 1,
            f"hom_ok{ci}": hom_ok_count,
            f"hom_pairs{ci}": PAIRS_PER_CURVE,
            f"image_ok{ci}": image_ok,
            f"kernel_ok{ci}": kernel_exact_ok,
            f"ok{ci}": local_ok,
        })
        print(
            f"| {ci} | {p} | {a} | {b} | {ap} | {bp} | "
            f"{n_src}/{n_dst} | {len(all_pts)} | "
            f"{hom_ok_count}/{PAIRS_PER_CURVE} | {local_ok} |",
            file=sys.stderr,
        )

    all_curves_ok = all(out[f"ok{i}"] for i in range(NUM_CURVES))
    all_flags = (
        out["all_prime_ok"] and out["all_nonsingular_ok"]
        and out["all_p5_exact_order5_ok"]
        and out["all_order_equal_ok"] and out["all_image_on_codomain_ok"]
        and out["all_kernel_exact_ok"] and out["all_hom_ok"]
    )
    hypothesis_ok = (
        violations == 0 and all_curves_ok and all_flags
        and out["total_hom_pairs_ok"] == NUM_CURVES * PAIRS_PER_CURVE
    )
    computation_ok = (
        violations == 0 and len(CURVES) == NUM_CURVES
        and out["total_points_checked"] > 0
        and all_flags
    )
    out.update({
        "all_curves_ok": all_curves_ok,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
        "violations": violations,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9039 verification in {elapsed:.3f}s; "
        f"curves={NUM_CURVES}, total_points={out['total_points_checked']}, "
        f"hom_pairs={out['total_hom_pairs_ok']}/"
        f"{NUM_CURVES * PAIRS_PER_CURVE}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
