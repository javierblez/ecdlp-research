#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8694 (ECDLP.R378.H1):
Bernstein-Lange completeness theorem on twisted Edwards curves
  E_{a, d}: a*x^2 + y^2 = 1 + d*x^2*y^2
over F_p for p in {1009, 2029} with a = 1:
  (1) Non-square d = 17: exhaustive verification over ALL |E|^2 ordered pairs
      (P, Q) in E_{1, 17}(F_p)^2 that 1 + d*x1*x2*y1*y2 != 0 and
      1 - d*x1*x2*y1*y2 != 0 (0 denominator zeros), plus 200 seeded triples
      per prime checking curve closure, commutativity, associativity, identity,
      and negation of the complete unified addition law.
  (2) Square d = 4 = 2^2: explicit denominator-zero failures (both
      1 - d*x1*x2*y1*y2 = 0 and 1 + d*x1*x2*y1*y2 = 0) via the universal
      partner construction Q = (±1/(t*y1), 1/(t*x1)) and exact exhaustive
      denominator-zero pair counts across all |E|^2 pairs.
"""

import json
import random
import sys
import time

SEED = 8694
PRIMES = (1009, 2029)
A = 1
D_NONSQUARE = 17
D_SQUARE = 4
T_SQRT_D = 2
TRIPLES_PER_PRIME = 200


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


def build_sqrt_table(p: int):
    tab = {}
    for r in range(p):
        tab.setdefault((r * r) % p, r)
    return tab


def enumerate_edwards(p: int, a: int, d: int, sq_tab):
    """Enumerate all affine points (x, y) in F_p^2 satisfying a*x^2 + y^2 = 1 + d*x^2*y^2."""
    pts = []
    for x in range(p):
        x2 = (x * x) % p
        denom = (1 - d * x2) % p
        num = (1 - a * x2) % p
        if denom == 0:
            if num == 0:
                for y in range(p):
                    pts.append((x, y))
            continue
        y2 = (num * pow(denom, -1, p)) % p
        if y2 in sq_tab:
            y0 = sq_tab[y2]
            if y0 == 0:
                pts.append((x, 0))
            else:
                pts.append((x, y0))
                pts.append((x, p - y0))
    return pts


def on_edwards(pt, p: int, a: int, d: int) -> bool:
    x, y = pt
    x2 = (x * x) % p
    y2 = (y * y) % p
    return (a * x2 + y2) % p == (1 + d * x2 * y2) % p


def edwards_add(p1, p2, p: int, a: int, d: int):
    x1, y1 = p1
    x2, y2 = p2
    t = (d * x1 % p * x2 % p * y1 % p * y2) % p
    d_plus = (1 + t) % p
    d_minus = (1 - t) % p
    if d_plus == 0 or d_minus == 0:
        return None
    x3 = ((x1 * y2 + y1 * x2) * pow(d_plus, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(d_minus, -1, p)) % p
    return (x3, y3)


def exhaustive_denom_zeros(pts, p: int, d: int):
    """Exact count of ordered pairs (P, Q) in pts^2 where 1 + d*x1*x2*y1*y2 = 0
    or 1 - d*x1*x2*y1*y2 = 0.
    Uses exact product-key w = (x*y) mod p multiplicities (mathematically
    identical to testing every ordered pair (P, Q) in pts x pts), and also
    cross-checks by direct pair iteration when |pts| <= 1100.
    """
    n = len(pts)
    mult = {}
    for x, y in pts:
        w = (x * y) % p
        mult[w] = mult.get(w, 0) + 1

    zero_plus = 0
    zero_minus = 0
    for w1, c1 in mult.items():
        if w1 == 0:
            continue
        inv_dw1 = pow((d * w1) % p, -1, p)
        # 1 - d*w1*w2 == 0 <=> w2 == inv_dw1
        c2_minus = mult.get(inv_dw1, 0)
        if c2_minus:
            zero_minus += c1 * c2_minus
        # 1 + d*w1*w2 == 0 <=> w2 == -inv_dw1
        c2_plus = mult.get((-inv_dw1) % p, 0)
        if c2_plus:
            zero_plus += c1 * c2_plus

    # Direct full |E|^2 cross-check on both p = 1009 and p = 2029 (<= 2200 points)
    direct_verified = False
    if n <= 2200:
        w_list = [(x * y) % p for x, y in pts]
        dp_cnt = 0
        dm_cnt = 0
        for w1 in w_list:
            dw1 = (d * w1) % p
            if dw1 == 0:
                continue
            target_m = pow(dw1, -1, p)
            target_p = (p - target_m) % p
            for w2 in w_list:
                if w2 == target_m:
                    dm_cnt += 1
                if w2 == target_p:
                    dp_cnt += 1
        assert dp_cnt == zero_plus and dm_cnt == zero_minus
        direct_verified = True

    return n * n, zero_plus, zero_minus, direct_verified


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    out = {
        "seed": SEED,
        "a": A,
        "d_nonsquare": D_NONSQUARE,
        "d_square": D_SQUARE,
        "t_sqrt_d_square": T_SQRT_D,
    }

    total_nonsq_pairs = 0
    total_nonsq_zero_plus = 0
    total_nonsq_zero_minus = 0
    total_sq_pairs = 0
    total_sq_zero_plus = 0
    total_sq_zero_minus = 0
    total_triples = 0
    total_closure_ok = 0
    total_comm_ok = 0
    total_assoc_ok = 0
    total_id_inv_ok = 0

    for p in PRIMES:
        prefix = f"p{p}"
        p_ok = is_prime(p)
        if not p_ok:
            violations += 1
        sq_tab = build_sqrt_table(p)

        # ---- (1) Non-square d = 17 ----
        leg_ns = pow(D_NONSQUARE, (p - 1) // 2, p)
        d_ns_is_nonsquare = (leg_ns == p - 1)
        if not d_ns_is_nonsquare:
            violations += 1

        pts_ns = enumerate_edwards(p, A, D_NONSQUARE, sq_tab)
        pairs_ns, zp_ns, zm_ns, direct_ns = exhaustive_denom_zeros(
            pts_ns, p, D_NONSQUARE
        )
        if zp_ns != 0 or zm_ns != 0:
            violations += 1

        # Verify complete unified addition group-law axioms on 200 seeded triples
        id_pt = (0, 1)
        closure_ok = 0
        comm_ok = 0
        assoc_ok = 0
        id_inv_ok = 0
        for _ in range(TRIPLES_PER_PRIME):
            p1 = rng.choice(pts_ns)
            p2 = rng.choice(pts_ns)
            p3 = rng.choice(pts_ns)
            p12 = edwards_add(p1, p2, p, A, D_NONSQUARE)
            p21 = edwards_add(p2, p1, p, A, D_NONSQUARE)
            p23 = edwards_add(p2, p3, p, A, D_NONSQUARE)
            if p12 is None or p21 is None or p23 is None:
                violations += 1
                continue
            lhs = edwards_add(p12, p3, p, A, D_NONSQUARE)
            rhs = edwards_add(p1, p23, p, A, D_NONSQUARE)
            if lhs is None or rhs is None:
                violations += 1
                continue
            if all(on_edwards(q, p, A, D_NONSQUARE) for q in (p12, p21, p23, lhs, rhs)):
                closure_ok += 1
            else:
                violations += 1
            if p12 == p21:
                comm_ok += 1
            else:
                violations += 1
            if lhs == rhs:
                assoc_ok += 1
            else:
                violations += 1
            neg_p1 = ((-p1[0]) % p, p1[1])
            if (
                edwards_add(p1, id_pt, p, A, D_NONSQUARE) == p1
                and edwards_add(p1, neg_p1, p, A, D_NONSQUARE) == id_pt
            ):
                id_inv_ok += 1
            else:
                violations += 1

        # ---- (2) Square d = 4 = 2^2: explicit denominator-zero counterexamples ----
        leg_sq = pow(D_SQUARE, (p - 1) // 2, p)
        d_sq_is_square = (leg_sq == 1) and ((T_SQRT_D * T_SQRT_D) % p == D_SQUARE)
        if not d_sq_is_square:
            violations += 1

        pts_sq = enumerate_edwards(p, A, D_SQUARE, sq_tab)
        pairs_sq, zp_sq, zm_sq, direct_sq = exhaustive_denom_zeros(
            pts_sq, p, D_SQUARE
        )
        if zp_sq == 0 or zm_sq == 0:
            violations += 1

        # Pick first point P = (x1, y1) with x1 != 0, y1 != 0 and construct
        # universal partners Q_minus = (1/(t*y1), 1/(t*x1)) -> 1 - d*x1*x2*y1*y2 = 0
        # and Q_plus = (-1/(t*y1), 1/(t*x1)) -> 1 + d*x1*x2*y1*y2 = 0
        witness_p = next((pt for pt in pts_sq if pt[0] != 0 and pt[1] != 0), None)
        if witness_p is None:
            violations += 1
            witness_ok = False
            wx1 = wy1 = wqmx = wqmy = wqpx = wqpy = -1
        else:
            wx1, wy1 = witness_p
            wqmx = pow((T_SQRT_D * wy1) % p, -1, p)
            wqmy = pow((T_SQRT_D * wx1) % p, -1, p)
            wqpx = (-wqmx) % p
            wqpy = wqmy
            q_minus = (wqmx, wqmy)
            q_plus = (wqpx, wqpy)
            dm_val = (1 - D_SQUARE * wx1 * wqmx * wy1 * wqmy) % p
            dp_val = (1 + D_SQUARE * wx1 * wqpx * wy1 * wqpy) % p
            witness_ok = (
                on_edwards(witness_p, p, A, D_SQUARE)
                and on_edwards(q_minus, p, A, D_SQUARE)
                and on_edwards(q_plus, p, A, D_SQUARE)
                and dm_val == 0
                and dp_val == 0
                and edwards_add(witness_p, q_minus, p, A, D_SQUARE) is None
                and edwards_add(witness_p, q_plus, p, A, D_SQUARE) is None
            )
            if not witness_ok:
                violations += 1

        out.update({
            f"{prefix}_is_prime": p_ok,
            f"{prefix}_nonsq_d_is_nonsquare": d_ns_is_nonsquare,
            f"{prefix}_nonsq_points": len(pts_ns),
            f"{prefix}_nonsq_pairs_checked": pairs_ns,
            f"{prefix}_nonsq_zero_plus": zp_ns,
            f"{prefix}_nonsq_zero_minus": zm_ns,
            f"{prefix}_nonsq_direct_double_loop": direct_ns,
            f"{prefix}_nonsq_triples_closure_ok": closure_ok,
            f"{prefix}_nonsq_triples_comm_ok": comm_ok,
            f"{prefix}_nonsq_triples_assoc_ok": assoc_ok,
            f"{prefix}_nonsq_triples_id_inv_ok": id_inv_ok,
            f"{prefix}_sq_d_is_square": d_sq_is_square,
            f"{prefix}_sq_points": len(pts_sq),
            f"{prefix}_sq_pairs_checked": pairs_sq,
            f"{prefix}_sq_zero_plus": zp_sq,
            f"{prefix}_sq_zero_minus": zm_sq,
            f"{prefix}_sq_direct_double_loop": direct_sq,
            f"{prefix}_sq_witness_ok": witness_ok,
            f"{prefix}_sq_witness_px": wx1,
            f"{prefix}_sq_witness_py": wy1,
            f"{prefix}_sq_witness_qminus_x": wqmx,
            f"{prefix}_sq_witness_qminus_y": wqmy,
            f"{prefix}_sq_witness_qplus_x": wqpx,
            f"{prefix}_sq_witness_qplus_y": wqpy,
        })

        total_nonsq_pairs += pairs_ns
        total_nonsq_zero_plus += zp_ns
        total_nonsq_zero_minus += zm_ns
        total_sq_pairs += pairs_sq
        total_sq_zero_plus += zp_sq
        total_sq_zero_minus += zm_sq
        total_triples += TRIPLES_PER_PRIME
        total_closure_ok += closure_ok
        total_comm_ok += comm_ok
        total_assoc_ok += assoc_ok
        total_id_inv_ok += id_inv_ok

    out.update({
        "total_nonsq_pairs_checked": total_nonsq_pairs,
        "total_nonsq_zero_plus": total_nonsq_zero_plus,
        "total_nonsq_zero_minus": total_nonsq_zero_minus,
        "total_sq_pairs_checked": total_sq_pairs,
        "total_sq_zero_plus": total_sq_zero_plus,
        "total_sq_zero_minus": total_sq_zero_minus,
        "total_triples": total_triples,
        "total_closure_ok": total_closure_ok,
        "total_comm_ok": total_comm_ok,
        "total_assoc_ok": total_assoc_ok,
        "total_id_inv_ok": total_id_inv_ok,
        "violations": violations,
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8694 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
