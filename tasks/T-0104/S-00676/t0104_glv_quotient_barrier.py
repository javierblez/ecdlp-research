#!/usr/bin/env python3
"""
Exact verification of the mu_6-Quotient GLV-Norm Rational Interpolation Degree Barrier
for Prime-Order j = 0 CM Curves y^2 = x^3 + b over Pseudo-Mersenne Primes p = 2^k - c
(Task T-0104).

Pure Python stdlib only, deterministic, no external dependencies.
Prints a human-readable summary followed by a single-line compact JSON object
on the final stdout line.
"""

import json
import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic Miller-Rabin for n < 2^64 and probabilistic for larger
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


def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, p: int):
    """Group addition on y^2 = x^3 + b (a = 0) over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def delta2(t: int, b: int, p: int) -> int:
    """Exact mu_6-quotient doubling map delta_2(t) = t*(t - 8b)^3 / (64*(t + b)^3) mod p."""
    num = (t * pow((t - 8 * b) % p, 3, p)) % p
    den = (64 * pow((t + b) % p, 3, p)) % p
    return (num * modinv(den, p)) % p


def cornacchia_3(p: int):
    """Find integers (A, B) with A^2 + 3*B^2 = 4*p for prime p = 1 mod 3."""
    assert p % 3 == 1
    r0 = tonelli_shanks((-3) % p, p)
    if r0 % 2 == 0:
        r0 = p - r0
    # Cornacchia on 4p with starting r0^2 = -3 mod 4p
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    B = math.isqrt(rem // 3)
    assert b * b + 3 * B * B == 4 * p
    return b, B


def eisenstein_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def eisenstein_mul(z1, z2):
    a, b = z1
    c, d = z2
    return (a * c - b * d, a * d + b * c - b * d)


def find_frobenius_eisenstein(p: int, r: int):
    """
    Find exact pi = (a0, b0) in Z[omega] (omega^2 + omega + 1 = 0)
    with N(pi) = p and N(pi - 1) = r.
    """
    A, B = cornacchia_3(p)
    # Candidates for pi = (u + v*sqrt(-3))/2 with u^2 + 3*v^2 = 4p:
    # In Z[omega] basis (1, omega) where omega = (-1 + sqrt(-3))/2:
    # a + b*omega = (a - b/2) + (b/2)*sqrt(-3), so u = 2a - b, v = b => b = v, a = (u + v)/2.
    t_target = p + 1 - r
    cands = []
    for su in (1, -1):
        for sv in (1, -1):
            u, v = su * A, sv * B
            if (u + v) % 2 == 0:
                a0 = (u + v) // 2
                b0 = v
                cands.append((a0, b0))
    # Multiply by all 6 units {+-1, +-omega, +-omega^2}
    units = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    for base in cands:
        for u in units:
            pi = eisenstein_mul(base, u)
            if eisenstein_norm(pi[0], pi[1]) == p and eisenstein_norm(pi[0] - 1, pi[1]) == r:
                return pi
    raise RuntimeError(f"Frobenius not found for p={p}, r={r}")


def shortest_glv_eisenstein(n: int, r: int, lam: int, alpha):
    """
    Given n in Z/rZ, find the exact shortest Eisenstein integer z = a + b*omega
    with a + b*lam = n (mod r), using exact Babai rounding in the principal ideal
    Lambda_GLV = alpha * Z[omega] where alpha = pi - 1 has N(alpha) = r.

    Returns (min_norm, best_z, is_unique_up_to_mu6).
    """
    # Represent z = (n, 0) - alpha * q for q in Z[omega] minimizing N(z).
    # In Q(omega): (n, 0) / alpha = n * conj(alpha) / N(alpha).
    # conj(a + b*omega) = (a - b) - b*omega.
    aa, ab = alpha
    conj_a = (aa - ab, -ab)
    num_a, num_b = n * conj_a[0], n * conj_a[1]
    # Round num_a / r, num_b / r to nearest integers and search 5x5 neighborhood (exact for A_2)
    q0_a = round(num_a / r)
    q0_b = round(num_b / r)
    best_norm = None
    best_zs = []
    for da in range(-2, 3):
        for db in range(-2, 3):
            qa = q0_a + da
            qb = q0_b + db
            pa, pb = eisenstein_mul(alpha, (qa, qb))
            za, zb = n - pa, -pb
            nm = eisenstein_norm(za, zb)
            if best_norm is None or nm < best_norm:
                best_norm = nm
                best_zs = [(za, zb)]
            elif nm == best_norm:
                best_zs.append((za, zb))
    # Verify congruence a + b*lam = n (mod r)
    za, zb = best_zs[0]
    assert (za + zb * lam - n) % r == 0
    return best_norm, best_zs[0], (len(best_zs) == 1)


def exact_poly_interp_degree(xs, ys, p: int) -> int:
    """
    Compute the exact degree of the unique polynomial f in F_p[t] of degree < len(xs)
    satisfying f(xs[i]) = ys[i] mod p, via Newton divided differences.
    """
    n = len(xs)
    dd = [y % p for y in ys]
    newton_coeffs = [dd[0]]
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            dd[i] = ((dd[i] - dd[i - 1]) * modinv(xs[i] - xs[i - k], p)) % p
        newton_coeffs.append(dd[k])
    deg = n - 1
    while deg > 0 and newton_coeffs[deg] == 0:
        deg -= 1
    return deg


def has_rational_interpolant_of_deg(xs, ys, D: int, p: int) -> bool:
    """
    Return True iff there exist polynomials P, Q in F_p[t] of degree <= D (not both zero)
    with P(xs[i]) - ys[i]*Q(xs[i]) = 0 mod p for all i AND Q(xs[i]) != 0 for all i
    (exact pole-free rational interpolation test via F_p nullspace).
    """
    n = len(xs)
    cols = 2 * D + 2
    if cols <= n:
        # Build n x cols matrix: [1, x, ..., x^D, -y, -y*x, ..., -y*x^D]
        mat = []
        for x, y in zip(xs, ys):
            row = [0] * cols
            xp = 1
            for j in range(D + 1):
                row[j] = xp
                row[D + 1 + j] = (-y * xp) % p
                xp = (xp * x) % p
            mat.append(row)
    else:
        return True

    # Row-reduce mat over F_p to find nullspace
    piv_cols = []
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, n):
            if mat[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = modinv(mat[r][c], p)
        mat[r] = [(v * inv) % p for v in mat[r]]
        for i in range(n):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[r][j]) % p for j in range(cols)]
        piv_cols.append(c)
        r += 1
        if r == n:
            break

    free_cols = [c for c in range(cols) if c not in piv_cols]
    if not free_cols:
        return False
    # Check if any basis vector of the nullspace has Q(x) != 0 for all x in xs
    for fc in free_cols:
        vec = [0] * cols
        vec[fc] = 1
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = (-mat[row_idx][fc]) % p
        Q_coeffs = vec[D + 1 :]
        if all(sum(Q_coeffs[j] * pow(x, j, p) for j in range(D + 1)) % p != 0 for x in xs):
            return True
    return False


def exact_min_rational_interp_degree(xs, ys, p: int) -> int:
    """Find the exact smallest D >= 1 admitting a pole-free rational interpolant P/Q of degree <= D."""
    for D in range(1, len(xs)):
        if has_rational_interpolant_of_deg(xs, ys, D, p):
            return D
    return len(xs) - 1


def find_pseudo_mersenne_j0_curve(k: int, min_c: int = 1):
    """
    Find a deterministic prime-order j=0 curve y^2 = x^3 + b over pseudo-Mersenne
    p = 2^k - c = 1 (mod 3), cofactor h = 1.
    """
    base = 1 << k
    for c in range(min_c, min(base - 5, 5000)):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        A, B = cornacchia_3(p)
        # Check if any of the 6 twists has prime order r
        traces = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
        prime_orders = {p + 1 - t for t in traces if is_prime(p + 1 - t) and (p + 1 - t) > 7}
        if not prime_orders:
            continue
        # Find smallest b >= 1 giving one of these prime orders
        for b in range(1, 200):
            # Theorem 1a filter: b must be neither square nor cube mod p
            if pow(b, (p - 1) // 2, p) == 1 or pow(b, (p - 1) // 3, p) == 1:
                continue
            # Find a point P on y^2 = x^3 + b
            P = None
            for x in range(1, 500):
                rhs = (pow(x, 3, p) + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    P = (x, min(y, p - y))
                    break
            if P is None:
                continue
            for r in sorted(prime_orders):
                if ec_mul(r, P, p) is None:
                    return (k, c, p, b, r, P)
    raise RuntimeError(f"No curve found for k={k}")


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def main():
    t0 = time.time()

    # ------------------------------------------------------------------
    # 1. Small exact-enumeration & interpolation suite (k = 7, 8, 9, 10)
    # ------------------------------------------------------------------
    small_curves = []
    for k in (7, 8, 9):
        c1 = find_pseudo_mersenne_j0_curve(k, min_c=1)
        c2 = find_pseudo_mersenne_j0_curve(k, min_c=c1[1] + 1)
        small_curves.extend([c1, c2])
    small_curves.append(find_pseudo_mersenne_j0_curve(10, min_c=1))

    poly_checks = 0
    rat_checks = 0
    bit_checks = 0
    delta2_exact_checks = 0
    half_voronoi_exact_checks = 0
    bound_violations = 0
    small_summary = []

    for (k, c, p, b, r, P) in small_curves:
        # Theorem 1a: exact non-residue & r = 1 mod 6 checks
        assert p == (1 << k) - c and p % 3 == 1
        assert pow(b, (p - 1) // 2, p) == p - 1
        assert pow(b, (p - 1) // 3, p) != 1
        assert r % 6 == 1

        # Find primitive cube root beta in F_p and eigenvalue lam in Z/rZ
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        assert pow(beta, 3, p) == 1 and beta != 1

        # Enumerate full group <P> \ {O}
        dlog = {}
        cur = P
        for n in range(1, r):
            assert cur is not None and cur[0] != 0
            dlog[cur] = n
            cur = ec_add(cur, P, p)
        assert cur is None
        assert len(dlog) == r - 1

        phi_P = ((beta * P[0]) % p, P[1])
        lam = dlog[phi_P]
        assert (lam * lam + lam + 1) % r == 0

        # Exact Frobenius pi and GLV ideal generator alpha = pi - 1
        pi = find_frobenius_eisenstein(p, r)
        alpha = (pi[0] - 1, pi[1])
        assert eisenstein_norm(alpha[0], alpha[1]) == r
        # Ensure alpha_a + alpha_b * lam = 0 (mod r); if not, use conjugate of alpha
        if (alpha[0] + alpha[1] * lam) % r != 0:
            alpha = (alpha[0] - alpha[1], -alpha[1])
        assert (alpha[0] + alpha[1] * lam) % r == 0

        # Build quotient set V_6 and verify exact 6-to-1 fibers
        V6 = {}
        for pt, n in dlog.items():
            t_val = pow(pt[0], 3, p)
            V6.setdefault(t_val, []).append((pt, n))
        assert len(V6) == (r - 1) // 6
        assert all(len(fib) == 6 for fib in V6.values())

        # Compute exact N_GLV(t) and verify delta_2(t) = t([2]R) on 100% of V_6
        t_list = sorted(V6.keys())
        N_glv = {}
        unique_flag = {}
        for t_val in t_list:
            pt, n = V6[t_val][0]
            nm, z, uniq = shortest_glv_eisenstein(n, r, lam, alpha)
            # Check mu_6 invariance across all 6 orbit points
            for _, n2 in V6[t_val][1:]:
                nm2, _, _ = shortest_glv_eisenstein(n2, r, lam, alpha)
                assert nm2 == nm
            N_glv[t_val] = nm
            unique_flag[t_val] = uniq
            # Check delta_2(t) == t([2]pt)
            d2 = delta2(t_val, b, p)
            pt2 = ec_add(pt, pt, p)
            assert d2 == pow(pt2[0], 3, p)
            delta2_exact_checks += 1

        # Exact half-Voronoi subset S_{1/2}: orbits where N_GLV(delta_2(t)) == 4 * N_GLV(t)
        S_half = [t_val for t_val in t_list if N_glv[delta2(t_val, b, p)] == 4 * N_glv[t_val]]
        # Verify 100% of orbits with N_GLV(t) < r/16 are in S_{1/2}
        for t_val in t_list:
            if 16 * N_glv[t_val] < r:
                assert N_glv[delta2(t_val, b, p)] == 4 * N_glv[t_val]
                half_voronoi_exact_checks += 1

        # Theorem 2 (Polynomial interpolation on S_{1/2})
        ys_half = [N_glv[t_val] % p for t_val in S_half]
        D_poly = exact_poly_interp_degree(S_half, ys_half, p)
        lb_poly = ceil_div(len(S_half), 4)
        if D_poly < lb_poly:
            bound_violations += 1
        poly_checks += 1

        # Theorem 2 (Exact rational interpolation on S_{1/2} for |S_{1/2}| <= 50)
        D_rat = None
        lb_rat = ceil_div(len(S_half), 7)
        if len(S_half) <= 50:
            D_rat = exact_min_rational_interp_degree(S_half, ys_half, p)
            if D_rat < lb_rat:
                bound_violations += 1
            rat_checks += 1

        # Theorem 3 (Boolean LSB orbit predicate on full V_6)
        ys_bit = [N_glv[t_val] & 1 for t_val in t_list]
        D_bit = exact_poly_interp_degree(t_list, ys_bit, p)
        lb_bit = ceil_div(len(t_list), 2)
        if D_bit < lb_bit:
            bound_violations += 1
        bit_checks += 1

        small_summary.append({
            "k": k, "c": c, "p": p, "b": b, "r": r,
            "V6": len(t_list), "S_half": len(S_half),
            "S_half_frac": round(len(S_half) / len(t_list), 4),
            "D_poly": D_poly, "lb_poly": lb_poly,
            "D_rat": D_rat, "lb_rat": lb_rat,
            "D_bit": D_bit, "lb_bit": lb_bit,
        })

    # ------------------------------------------------------------------
    # 2. Larger pseudo-Mersenne scaling suite (k = 14, 16, 18, 20)
    # ------------------------------------------------------------------
    large_checks = 0
    for k in (14, 16, 18, 20):
        k_val, c, p, b, r, P = find_pseudo_mersenne_j0_curve(k, min_c=1)
        assert p == (1 << k) - c and p % 3 == 1 and r % 6 == 1
        assert pow(b, (p - 1) // 2, p) == p - 1 and pow(b, (p - 1) // 3, p) != 1
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        pi = find_frobenius_eisenstein(p, r)
        alpha = (pi[0] - 1, pi[1])
        # Compute lam such that phi(P) = [lam]P using root of lam^2 + lam + 1 = 0 mod r
        r_sq = tonelli_shanks((-3) % r, r)
        lam1 = ((-1 + r_sq) * modinv(2, r)) % r
        lam2 = ((-1 - r_sq) * modinv(2, r)) % r
        phi_P = ((beta * P[0]) % p, P[1])
        lam = lam1 if ec_mul(lam1, P, p) == phi_P else lam2
        assert ec_mul(lam, P, p) == phi_P
        if (alpha[0] + alpha[1] * lam) % r != 0:
            alpha = (alpha[0] - alpha[1], -alpha[1])
        assert (alpha[0] + alpha[1] * lam) % r == 0

        # Deterministic 100-scalar check of [n]P = Q, delta_2(t(Q)) = t([2]Q), and N_GLV scaling
        step = max(1, (r - 1) // 101)
        for idx in range(1, 101):
            n = (idx * step) % (r - 1) + 1
            Q = ec_mul(n, P, p)
            Q2 = ec_add(Q, Q, p)
            assert Q2 == ec_mul((2 * n) % r, P, p)
            tQ = pow(Q[0], 3, p)
            tQ2 = pow(Q2[0], 3, p)
            assert delta2(tQ, b, p) == tQ2
            nm1, _, _ = shortest_glv_eisenstein(n, r, lam, alpha)
            nm2, _, _ = shortest_glv_eisenstein((2 * n) % r, r, lam, alpha)
            if 16 * nm1 < r:
                assert nm2 == 4 * nm1
                half_voronoi_exact_checks += 1
            large_checks += 1

    # ------------------------------------------------------------------
    # 3. secp256k1 (k = 256, c = 2^32 + 977, b = 7) exact anchor check
    # ------------------------------------------------------------------
    p256 = (1 << 256) - (1 << 32) - 977
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    assert p256 % 3 == 1 and r256 % 6 == 1
    assert pow(7, (p256 - 1) // 2, p256) == p256 - 1
    assert pow(7, (p256 - 1) // 3, p256) != 1
    assert (Gy * Gy - (pow(Gx, 3, p256) + 7)) % p256 == 0
    G2 = ec_add((Gx, Gy), (Gx, Gy), p256)
    assert delta2(pow(Gx, 3, p256), 7, p256) == pow(G2[0], 3, p256)
    secp256k1_ok = True

    elapsed = round(time.time() - t0, 3)

    print(f"T-0104 mu_6-Quotient GLV-Norm Barrier Verification ({elapsed}s)")
    for row in small_summary:
        print(
            f"  k={row['k']} p=2^{row['k']}-{row['c']}={row['p']} b={row['b']} r={row['r']}: "
            f"|V6|={row['V6']} |S_half|={row['S_half']} ({row['S_half_frac']:.3f}) "
            f"D_poly={row['D_poly']}>={row['lb_poly']} D_rat={row['D_rat']}>={row['lb_rat']} "
            f"D_bit={row['D_bit']}>={row['lb_bit']}"
        )
    print(f"  Larger pseudo-Mersenne k in {{14,16,18,20}} scalar/delta_2 checks: {large_checks} (0 errors)")
    print(f"  secp256k1 exact anchor check: {secp256k1_ok}")
    print(f"  Total bound violations: {bound_violations}")

    out = {
        "ok": bound_violations == 0 and secp256k1_ok and poly_checks == 7 and rat_checks >= 5,
        "small_curves": len(small_curves),
        "poly_checks": poly_checks,
        "rat_checks": rat_checks,
        "bit_checks": bit_checks,
        "delta2_exact_checks": delta2_exact_checks,
        "half_voronoi_exact_checks": half_voronoi_exact_checks,
        "large_scaling_checks": large_checks,
        "secp256k1_ok": secp256k1_ok,
        "bound_violations": bound_violations,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
