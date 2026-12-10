import json


def mod_inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def semaev_s3(x1, x2, x3, a, b, p):
    return (
        ((x1 - x2) ** 2) * (x3 ** 2)
        - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
        + (x1 * x2 - a) ** 2
        - 4 * b * (x1 + x2)
    ) % p


def poly_mul(P, Q):
    out = {}
    for e1, c1 in P.items():
        if c1 == 0:
            continue
        for e2, c2 in Q.items():
            if c2 == 0:
                continue
            e = tuple(a + b for a, b in zip(e1, e2))
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def poly_add(P, Q, sign=1):
    out = dict(P)
    for e, c in Q.items():
        out[e] = out.get(e, 0) + sign * c
    return {e: c for e, c in out.items() if c != 0}


def symbolic_s3(a_val, b_val):
    # Variables: (x1, x2, x3)
    x1 = {(1, 0, 0): 1}
    x2 = {(0, 1, 0): 1}
    x3 = {(0, 0, 1): 1}
    c_a = {(0, 0, 0): a_val} if a_val else {}
    c_b = {(0, 0, 0): b_val} if b_val else {}

    t1 = poly_mul(poly_mul(poly_add(x1, x2, -1), poly_add(x1, x2, -1)), poly_mul(x3, x3))
    x1x2 = poly_mul(x1, x2)
    x1px2 = poly_add(x1, x2)
    inner = poly_add(poly_mul(x1px2, poly_add(x1x2, c_a)), poly_mul({(0, 0, 0): 2}, c_b))
    t2 = poly_mul(poly_mul({(0, 0, 0): -2}, inner), x3)
    t3 = poly_mul(poly_add(x1x2, c_a, -1), poly_add(x1x2, c_a, -1))
    t4 = poly_mul({(0, 0, 0): -4}, poly_mul(c_b, x1px2))

    return poly_add(poly_add(poly_add(t1, t2), t3), t4)


def poly_eval_mod(P, vals, p):
    acc = 0
    for (e1, e2, e3), c in P.items():
        acc = (acc + c * pow(vals[0], e1, p) * pow(vals[1], e2, p) * pow(vals[2], e3, p)) % p
    return acc


def find_cube_root_of_unity(p):
    # Requires p % 3 == 1
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError("no cube root")


def sample_curve_points(a, b, p, limit=40):
    pts = []
    for x in range(1, p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Tonelli-Shanks or simple root for p % 4 == 3 / general small p
            for y in range(1, p):
                if (y * y) % p == rhs:
                    pts.append((x, y))
                    break
        if len(pts) >= limit:
            break
    return pts


def poly_mul_mod(P, Q, p):
    out = {}
    for e1, c1 in P.items():
        if c1 == 0:
            continue
        for e2, c2 in Q.items():
            if c2 == 0:
                continue
            e = tuple(a + b for a, b in zip(e1, e2))
            out[e] = (out.get(e, 0) + c1 * c2) % p
    return {e: c for e, c in out.items() if c != 0}


def compute_orbit_norm_degree(b_val, p):
    beta = find_cube_root_of_unity(p)
    base = symbolic_s3(0, b_val)
    prod = {(0, 0, 0): 1}
    for i in range(3):
        bi = pow(beta, i, p)
        for j in range(3):
            bj = pow(beta, j, p)
            shifted = {}
            for (e1, e2, e3), c in base.items():
                val = (c * pow(bi, e1, p) * pow(bj, e2, p)) % p
                if val:
                    shifted[(e1, e2, e3)] = val
            prod = poly_mul_mod(prod, shifted, p)
    all_div_3 = all(e1 % 3 == 0 and e2 % 3 == 0 and e3 % 3 == 0 for (e1, e2, e3) in prod)
    u_poly = {(e1 // 3, e2 // 3, e3 // 3): c for (e1, e2, e3), c in prod.items()}
    total_deg_x = max(sum(e) for e in prod)
    total_deg_u = max(sum(e) for e in u_poly)
    max_var_deg_u = max(max(e) for e in u_poly)
    return {
        "p": p,
        "all_exponents_div_by_3": all_div_3,
        "orbit_norm_total_deg_in_x": total_deg_x,
        "orbit_norm_total_deg_in_u": total_deg_u,
        "orbit_norm_var_deg_in_u": max_var_deg_u,
        "orbit_norm_monomials": len(u_poly),
    }


def s4_degree_and_sparsity(a_val, b_val, p):
    # S_4(x1, x2, x3, x4) = Res_X(S_3(x1, x2, X), S_3(x3, x4, X))
    # Both are quadratic in X: A*X^2 + B*X + C and D*X^2 + E*X + F
    # Sylvester resultant of two quadratics:
    # (A*F - C*D)^2 - (A*E - B*D)*(B*F - C*E)
    def pmul(P, Q):
        out = {}
        for e1, c1 in P.items():
            for e2, c2 in Q.items():
                e = tuple(x + y for x, y in zip(e1, e2))
                out[e] = (out.get(e, 0) + c1 * c2) % p
        return {e: c for e, c in out.items() if c != 0}

    def padd(P, Q, s=1):
        out = dict(P)
        for e, c in Q.items():
            out[e] = (out.get(e, 0) + s * c) % p
        return {e: c for e, c in out.items() if c != 0}

    def s3_quad_coeffs(idx1, idx2):
        def var(i):
            e = [0, 0, 0, 0]
            e[i] = 1
            return {tuple(e): 1}

        def const(v):
            v = v % p
            return {(0, 0, 0, 0): v} if v else {}

        x1, x2 = var(idx1), var(idx2)
        diff = padd(x1, x2, -1)
        A = pmul(diff, diff)
        x1px2 = padd(x1, x2)
        x1x2 = pmul(x1, x2)
        B = pmul(const(-2), padd(pmul(x1px2, padd(x1x2, const(a_val))), const(2 * b_val)))
        C = padd(pmul(padd(x1x2, const(a_val), -1), padd(x1x2, const(a_val), -1)), pmul(const(-4 * b_val), x1px2))
        return A, B, C

    A, B, C = s3_quad_coeffs(0, 1)
    D, E, F = s3_quad_coeffs(2, 3)
    AF_CD = padd(pmul(A, F), pmul(C, D), -1)
    AE_BD = padd(pmul(A, E), pmul(B, D), -1)
    BF_CE = padd(pmul(B, F), pmul(C, E), -1)
    res = padd(pmul(AF_CD, AF_CD), pmul(AE_BD, BF_CE), -1)
    total_deg = max(sum(e) for e in res)
    var_deg = max(max(e) for e in res)
    deg_mod3 = sorted({sum(e) % 3 for e in res})
    return {
        "total_deg": total_deg,
        "max_var_deg": var_deg,
        "monomials": len(res),
        "degrees_mod_3": deg_mod3,
    }


def main():
    s3_gen = symbolic_s3(3, 7)
    s3_j0 = symbolic_s3(0, 7)

    gen_deg = max(sum(e) for e in s3_gen)
    j0_deg = max(sum(e) for e in s3_j0)
    j0_degs_mod3 = sorted({sum(e) % 3 for e in s3_j0})

    # Verify S_3(P, Q, -(P+Q)) == 0 and non-invariance under independent beta*x_1 across 10 j=0 curves (p == 1 mod 3)
    primes = [103, 109, 127, 139, 151, 157, 163, 181, 193, 199]
    curves_tested = 0
    s3_identity_passed = 0
    diag_equivariance_passed = 0
    independent_u_counterexamples = 0

    for idx, p in enumerate(primes):
        b = 1 + (idx % 7)
        beta = find_cube_root_of_unity(p)
        pts = sample_curve_points(0, b, p, limit=30)
        curves_tested += 1
        ok_curve = True
        ok_diag = True
        found_counterex = False
        for P in pts[:12]:
            for Q in pts[:12]:
                R = ec_neg(ec_add(P, Q, 0, p), p)
                if R is None or P[0] == Q[0] or P[0] == R[0] or Q[0] == R[0]:
                    continue
                v = semaev_s3(P[0], Q[0], R[0], 0, b, p)
                if v != 0:
                    ok_curve = False
                # Diagonal mu_3 action: S_3(beta*x1, beta*x2, beta*x3) == beta * S_3(x1, x2, x3) == 0
                v_diag = semaev_s3((beta * P[0]) % p, (beta * Q[0]) % p, (beta * R[0]) % p, 0, b, p)
                if v_diag != 0:
                    ok_diag = False
                # Independent mu_3 action on x_1 only (keeps u_1 = x_1^3 fixed!):
                v_indep = semaev_s3((beta * P[0]) % p, Q[0], R[0], 0, b, p)
                if v_indep != 0:
                    found_counterex = True
        if ok_curve:
            s3_identity_passed += 1
        if ok_diag:
            diag_equivariance_passed += 1
        if found_counterex:
            independent_u_counterexamples += 1

    # Compute exact G_6-invariant orbit norm degree in u_i = x_i^3
    norm_info = compute_orbit_norm_degree(7, 103)

    # Compare S_4 for generic a != 0 vs j = 0 (a = 0)
    s4_gen = s4_degree_and_sparsity(3, 7, 103)
    s4_j0 = s4_degree_and_sparsity(0, 7, 103)

    out = {
        "ok": True,
        "verdict": "refutes",
        "s3_generic_total_deg": gen_deg,
        "s3_generic_monomials": len(s3_gen),
        "s3_j0_total_deg": j0_deg,
        "s3_j0_monomials": len(s3_j0),
        "s3_j0_degrees_mod_3": j0_degs_mod3,
        "curves_tested": curves_tested,
        "s3_identity_passed": s3_identity_passed,
        "diag_equivariance_passed": diag_equivariance_passed,
        "independent_u_counterexamples": independent_u_counterexamples,
        "orbit_norm_in_u": norm_info,
        "s4_generic": s4_gen,
        "s4_j0": s4_j0,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
