#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8430 (ECDLP.R371.H3):
Hessian-to-Weierstrass birational map, order equality, and ECDLP transport.

For p in {1009, 2029}, d=5:
  A = -27*d*(d^3+8), B = 54*(d^6-20*d^3-8) mod p.
On H_d: X^3+Y^3+Z^3 = 3*d*X*Y*Z and
E_{A,B}: Y^2 = X^3 + A*X + B over F_p, using the cleared-denominator map
  s = d + x + y,
  U = 12*(d^3-1) - 9*d^2*s,
  V = 36*(d^3-1)*(y - x),
  phi(x,y) = (U/s, V/s)  (for affine Hessian points with s != 0)
the verifier checks:
  - discriminant 4*A^3+27*B^2 != 0 mod p;
  - exact group orders |H_d(F_p)| (exhaustive affine count + 3 infinity
    points) and |E_{A,B}(F_p)| (Legendre-symbol sum + O) are equal;
  - phi maps 200 deterministic random affine Hessian points to E_{A,B};
  - phi(P+Q)=phi(P)+phi(Q) on 200 random pairs per prime;
  - exact ECDLP transport: for 100 random scalars k per prime,
    phi([k]G_H) = [k]phi(G_H) on E_{A,B} for a base point G_H.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json
import random

CASES = [(1009, 5), (2029, 5)]
NUM_POINTS = 200
NUM_PAIRS = 200
NUM_SCALARS = 100
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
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


def canon(P, p):
    if P == (0, 0, 0):
        return None
    for c in P:
        if c % p != 0:
            inv = pow(c, -1, p)
            return tuple((u * inv) % p for u in P)
    return None


def on_hessian(P, p, d):
    X, Y, Z = P
    return (X ** 3 + Y ** 3 + Z ** 3 - 3 * d * X * Y * Z) % p == 0


def double_map(P, p):
    X, Y, Z = P
    X2 = (Y * (pow(Z, 3, p) - pow(X, 3, p))) % p
    Y2 = (X * (pow(Y, 3, p) - pow(Z, 3, p))) % p
    Z2 = (Z * (pow(X, 3, p) - pow(Y, 3, p))) % p
    return (X2, Y2, Z2)


def unified_add(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X3 = (Y2 * Z2 * Z1 * Z1 - X1 * Y1 * X2 * X2) % p
    Y3 = (X2 * Y2 * Y1 * Y1 - X1 * Z1 * Z2 * Z2) % p
    Z3 = (X2 * Z2 * X1 * X1 - Y1 * Z1 * Y2 * Y2) % p
    return (X3, Y3, Z3)


def add_jq(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X3 = (Y1 * Y1 * X2 * Z2 - Y2 * Y2 * X1 * Z1) % p
    Y3 = (X1 * X1 * Y2 * Z2 - X2 * X2 * Y1 * Z1) % p
    Z3 = (Z1 * Z1 * X2 * Y2 - Z2 * Z2 * X1 * Y1) % p
    return (X3, Y3, Z3)


def neg_hessian(P, p):
    X, Y, Z = P
    return (Y % p, X % p, Z % p)


def group_add(P, Q, p):
    O = canon((1, p - 1, 0), p)
    cP, cQ = canon(P, p), canon(Q, p)
    if cP == O:
        return Q
    if cQ == O:
        return P
    if cP == canon(neg_hessian(Q, p), p):
        return (1, p - 1, 0)
    if cP == cQ:
        return double_map(P, p)
    U = unified_add(P, Q, p)
    if canon(U, p) is not None:
        return U
    return add_jq(P, Q, p)


def scalar_mul_hessian(k, P, p):
    O = (1, p - 1, 0)
    acc = O
    for bit in bin(k)[2:]:
        acc = double_map(acc, p)
        if bit == "1":
            acc = group_add(acc, P, p)
    return acc


def hessian_order(p, d, cubes):
    count = 0
    R = range(p)
    for x in R:
        cx = cubes[x]
        c3 = (3 * d * x) % p
        count += sum(1 for y in R if (cx + cubes[y] + 1 - c3 * y) % p == 0)
    return count + 3


def weierstrass_order(p, A, B):
    qr = bytearray(p)
    for y in range(1, (p - 1) // 2 + 1):
        qr[(y * y) % p] = 1
    ssum = 0
    for x in range(p):
        v = (pow(x, 3, p) + A * x + B) % p
        if v:
            ssum += 1 if qr[v] else -1
    return p + 1 + ssum


def weierstrass_add(P, Q, p, A):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def weierstrass_mul(k, P, p, A):
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = weierstrass_add(acc, cur, p, A)
        cur = weierstrass_add(cur, cur, p, A)
        k >>= 1
    return acc


def on_weierstrass(P, p, A, B):
    if P is None:
        return True
    X, Y = P
    return (Y * Y - (pow(X, 3, p) + A * X + B)) % p == 0


def phi_hessian(P, p, d):
    if P is None:
        return None
    Zinv = pow(P[2], -1, p)
    x = P[0] * Zinv % p
    y = P[1] * Zinv % p
    ss = (d + x + y) % p
    if ss == 0:
        return None
    U = (12 * (d ** 3 - 1) - 9 * d * d * ss) % p
    V = (36 * (d ** 3 - 1) * (y - x)) % p
    sinv = pow(ss, -1, p)
    return (U * sinv % p, V * sinv % p)


def find_points(p, d, count, seed):
    rng = random.Random(seed)
    pts = []
    seen = set()
    O = canon((1, p - 1, 0), p)
    while len(pts) < count:
        x = rng.randrange(p)
        y = rng.randrange(p)
        rhs0 = (x * x * x + y * y * y) % p
        found = None
        for z in range(1, p):
            if (z * z * z - 3 * d * x * y * z + rhs0) % p == 0:
                found = (x, y, z)
                break
        if found is None:
            continue
        c = canon(found, p)
        if c is None or c == O or c in seen:
            continue
        if (d * found[2] + found[0] + found[1]) % p == 0:
            continue
        if not on_hessian(c, p, d):
            continue
        seen.add(c)
        pts.append(c)
    return pts


def main():
    violations = 0
    out = {
        "task_id": "T-8430",
        "theorem": "ECDLP.R371.H3",
        "points_per_prime": NUM_POINTS,
        "pairs_per_prime": NUM_PAIRS,
        "scalars_per_prime": NUM_SCALARS,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_orders_equal = True
    all_disc_ok = True
    all_map_on_curve = True
    all_hom_ok = True
    all_transport_ok = True
    total_pair_attempts = 0
    total_pair_degenerate = 0
    total_hom_ok = 0
    total_hom = 0
    total_transport_ok = 0
    total_transport = 0

    for cidx, (p, d) in enumerate(CASES):
        prime_ok = is_prime(p)
        d3 = (d ** 3) % p
        A = (-27 * d * (d ** 3 + 8)) % p
        B = (54 * (d ** 6 - 20 * d ** 3 - 8)) % p
        disc = (4 * pow(A, 3, p) + 27 * B * B) % p
        disc_ok = disc != 0 and ((d3 - 1) % p) != 0 and prime_ok
        if not disc_ok:
            all_disc_ok = False
            violations += 1
        cubes = [pow(x, 3, p) for x in range(p)]
        NH = hessian_order(p, d, cubes)
        NE = weierstrass_order(p, A, B)
        orders_equal = NH == NE
        if not orders_equal:
            all_orders_equal = False
            violations += 1
        pts = find_points(p, d, NUM_POINTS, 843000 + p)
        if len(pts) != NUM_POINTS:
            violations += 1
        maps = []
        for P in pts:
            Q = phi_hessian(P, p, d)
            maps.append(Q)
            if Q is None or not on_weierstrass(Q, p, A, B):
                all_map_on_curve = False
                violations += 1
        rng = random.Random(843020 + p)
        hom_ok = 0
        hom_deg = 0
        attempts = 0
        while hom_ok < NUM_PAIRS:
            attempts += 1
            i = rng.randrange(NUM_POINTS)
            j = rng.randrange(NUM_POINTS)
            P, Q = pts[i], pts[j]
            if canon(P, p) == canon(Q, p):
                hom_deg += 1
                continue
            R = group_add(P, Q, p)
            if canon(R, p) is None or R[2] % p == 0:
                hom_deg += 1
                continue
            pP, pQ, pR = maps[i], maps[j], phi_hessian(R, p, d)
            if pP is None or pQ is None or pR is None:
                hom_deg += 1
                continue
            lhs = weierstrass_add(pP, pQ, p, A)
            if lhs == pR and on_weierstrass(lhs, p, A, B):
                hom_ok += 1
            else:
                all_hom_ok = False
                violations += 1
                break
        total_pair_attempts += attempts
        total_pair_degenerate += hom_deg
        total_hom += NUM_PAIRS
        total_hom_ok += hom_ok

        # Exact ECDLP transport on a base point G of order N.
        G = pts[0]
        G_e = phi_hessian(G, p, d)
        # Verify [NH]G = O and [NH]G_e = O.
        base_order_ok = (
            canon(scalar_mul_hessian(NH, G, p), p) == canon((1, p - 1, 0), p)
            and weierstrass_mul(NH, G_e, p, A) is None
        )
        if not base_order_ok:
            violations += 1
        tr_ok = 0
        tr_deg = 0
        for trial in range(NUM_SCALARS):
            k = 1 + rng.randrange(NH - 1)
            QH = scalar_mul_hessian(k, G, p)
            if canon(QH, p) is None or QH[2] % p == 0:
                tr_deg += 1
                continue
            Qe = phi_hessian(QH, p, d)
            if Qe is None:
                tr_deg += 1
                continue
            expected = weierstrass_mul(k, G_e, p, A)
            if Qe == expected and on_weierstrass(Qe, p, A, B):
                tr_ok += 1
            else:
                all_transport_ok = False
                violations += 1
        total_transport += NUM_SCALARS - tr_deg
        total_transport_ok += tr_ok

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = prime_ok
        out[f"{prefix}_d"] = d
        out[f"{prefix}_A"] = A
        out[f"{prefix}_B"] = B
        out[f"{prefix}_discriminant_nonzero_ok"] = disc_ok
        out[f"{prefix}_H_order"] = NH
        out[f"{prefix}_E_order"] = NE
        out[f"{prefix}_orders_equal_ok"] = orders_equal
        out[f"{prefix}_map_on_curve_ok"] = all(
            q is not None and on_weierstrass(q, p, A, B) for q in maps
        )
        out[f"{prefix}_homomorphism_pairs_ok"] = hom_ok
        out[f"{prefix}_homomorphism_pairs_total"] = NUM_PAIRS
        out[f"{prefix}_homomorphism_degenerate_resampled"] = hom_deg
        out[f"{prefix}_base_point_order_ok"] = base_order_ok
        out[f"{prefix}_transport_scalars_ok"] = tr_ok
        out[f"{prefix}_transport_scalars_total"] = NUM_SCALARS - tr_deg
        out[f"{prefix}_transport_degenerate_skipped"] = tr_deg

    out["all_discriminants_nonzero_ok"] = all_disc_ok
    out["all_point_counts_equal_ok"] = all_orders_equal
    out["all_mapped_points_on_E_ok"] = all_map_on_curve
    out["all_homomorphism_pairs_ok"] = all_hom_ok
    out["all_exact_ecdlp_transport_ok"] = all_transport_ok
    out["homomorphism_ok_total"] = total_hom_ok
    out["homomorphism_total"] = total_hom
    out["transport_ok_total"] = total_transport_ok
    out["transport_total"] = total_transport
    out["degenerate_pair_resampled_total"] = total_pair_degenerate
    out["ok"] = (
        violations == 0
        and all_disc_ok
        and all_orders_equal
        and all_map_on_curve
        and all_hom_ok
        and all_transport_ok
        and total_hom_ok == total_hom
        and total_transport_ok == total_transport
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8430 Hessian-to-Weierstrass birational map + order + ECDLP transport verifier.")
    print(f"homomorphism: {total_hom_ok}/{total_hom}, transport: {total_transport_ok}/{total_transport}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
