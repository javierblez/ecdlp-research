#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8410 (ECDLP.R405J0.H3):
beta-conjugate 3-torsion invariance and all 3 distinct 3-isogeny codomains
on E_b(F_p) for p in {1009, 2029, 4099}.

For each prime p in {1009, 2029, 4099} (all p = 1 mod 3):
  - chooses b = 16 and x0 = (-4) mod p so that x0^3 = -64 = -4*b (mod p)
    and y0^2 = -48 = (4*(2*beta+1))^2 is a nonzero square in F_p, yielding
    3 distinct F_p-rational 3-torsion x-coordinates x_i = beta^i * x0 and
    3 distinct order-3 subgroups K_i = {O, (x_i, y0), (x_i, -y0)} <= E_b(F_p);
  - checks beta^2 + beta + 1 = 0 (mod p), x_i^3 = -4*b (mod p),
    A_i = -30*x_i^2 = beta^(2i)*A_0 (mod p), B' = 253*b (mod p),
    all 3 codomains E'_i : y^2 = x^3 + A_i*x + B' are pairwise distinct
    (A_0, A_1, A_2 pairwise distinct mod p);
  - checks identical nonzero discriminant 4*A_i^3 + 27*B'^2 = 243*b^2 != 0 (mod p)
    and identical j-invariant 1728*(4*A_i^3)/(4*A_i^3 + 27*B'^2) = -12288000 (mod p);
  - exhaustively enumerates all affine points of E_b(F_p) and all 3 codomains
    E'_i(F_p) to verify exact group orders |E'_0| = |E'_1| = |E'_2| = |E_b|;
  - verifies the explicit F_p-isomorphisms iota_i(x, y) = (beta^i * x, y) :
    E'_0 -> E'_i exhaustively on every affine point of E'_0(F_p) (bijective);
  - verifies each explicit Velu 3-isogeny psi_i : E_b -> E'_i maps every
    non-kernel affine point of E_b(F_p) onto E'_i(F_p), has exact kernel K_i
    of size 3 with unreduced [3]P_i = O, and satisfies psi_i(P+Q) = psi_i(P)+psi_i(Q)
    on deterministic sample pairs.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

PRIMES = (1009, 2029, 4099)
CURVE_B = 16
J_TARGET = -12288000
HOM_SAMPLES = 50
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


def find_beta(p):
    """Smallest primitive cube root of unity beta in F_p (beta^2 + beta + 1 = 0)."""
    for g in range(2, p):
        cand = pow(g, (p - 1) // 3, p)
        if cand != 1 and (cand * cand + cand + 1) % p == 0:
            return min(cand, (cand * cand) % p)
    raise ValueError(f"No cube root of unity mod {p}")


def ec_add(P, Q, A, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, A, p):
    """Unreduced binary scalar multiplication (never reduces k modulo order)."""
    acc = None
    base = P
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, base, A, p)
        base = ec_add(base, base, A, p)
        n >>= 1
    return acc


def enumerate_curve(A, B, p):
    """Exact affine point set on y^2 = x^3 + A*x + B over F_p."""
    sq_roots = {}
    sq_roots[0] = (0,)
    for y in range(1, (p - 1) // 2 + 1):
        sq_roots[(y * y) % p] = (y, p - y)
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + A * x + B) % p
        ys = sq_roots.get(rhs)
        if ys is not None:
            for y in ys:
                pts.append((x, y))
    return pts


def velu_3_isogeny(P, x0, b, p):
    """Velu 3-isogeny psi : E_b -> E'_{A', B'} with kernel {O, (x0, +-y0)}.
    Here x0^3 = -4*b, g_x = 3*x0^2, g_y^2 = 4*y0^2 = -12*b, v = 6*x0^2, u = -12*b.
    For P = (x, y) not in kernel (t = x - x0 != 0):
      X = x + v/t + u/t^2 = x + 6*x0^2/t - 12*b/t^2
      Y = y * (1 - v/t^2 - 2*u/t^3) = y * (1 - 6*x0^2/t^2 + 24*b/t^3)
    """
    if P is None:
        return None
    x, y = P
    t = (x - x0) % p
    if t == 0:
        return None
    inv_t = pow(t, -1, p)
    inv_t2 = (inv_t * inv_t) % p
    inv_t3 = (inv_t2 * inv_t) % p
    v = (6 * x0 * x0) % p
    u = (-12 * b) % p
    X = (x + v * inv_t + u * inv_t2) % p
    Y = (y * (1 - v * inv_t2 - 2 * u * inv_t3)) % p
    return (X, Y)


def main():
    violations = 0
    out = {
        "task_id": "T-8410",
        "theorem": "ECDLP.R405J0.H3",
        "curve_b": CURVE_B,
        "j_target_int": J_TARGET,
        "hom_samples_per_codomain": HOM_SAMPLES,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_primes_ok = True
    all_beta_ok = True
    all_roots_ok = True
    all_codomains_distinct = True
    all_discriminants_ok = True
    all_j_invariants_ok = True
    all_orders_equal = True
    all_isos_ok = True
    all_velu_ok = True
    total_iso_checks = 0
    total_velu_img_checks = 0
    total_velu_hom_checks = 0

    for p in PRIMES:
        prime_ok = is_prime(p) and (p % 3 == 1)
        if not prime_ok:
            all_primes_ok = False
            violations += 1

        b = CURVE_B % p
        beta = find_beta(p)
        beta_ok = (beta != 1) and ((beta * beta + beta + 1) % p == 0)
        if not beta_ok:
            all_beta_ok = False
            violations += 1

        x0 = (-4) % p
        # Rational y0 satisfying y0^2 = x0^3 + b = -48 = (4*(2*beta+1))^2 mod p
        y0 = (4 * (2 * beta + 1)) % p
        if (y0 * y0 - (pow(x0, 3, p) + b)) % p != 0 or y0 == 0:
            violations += 1

        roots = [(pow(beta, i, p) * x0) % p for i in range(3)]
        A_list = [(-30 * r * r) % p for r in roots]
        Bp = (253 * b) % p

        # Check x_i^3 = -4*b, A_i = beta^(2i)*A_0, and 3 distinct codomains
        roots_ok = (len(set(roots)) == 3)
        for i in range(3):
            if (pow(roots[i], 3, p) + 4 * b) % p != 0:
                roots_ok = False
            if A_list[i] != (pow(beta, 2 * i, p) * A_list[0]) % p:
                roots_ok = False
        if not roots_ok:
            all_roots_ok = False
            violations += 1

        distinct_A_ok = (len(set(A_list)) == 3)
        if not distinct_A_ok:
            all_codomains_distinct = False
            violations += 1

        # Discriminants and j-invariants
        expected_disc = (243 * b * b) % p
        expected_j = J_TARGET % p
        discs = [
            (4 * pow(A_list[i], 3, p) + 27 * pow(Bp, 2, p)) % p
            for i in range(3)
        ]
        disc_ok = (
            expected_disc != 0
            and all(d == expected_disc for d in discs)
            and discs[0] == discs[1] == discs[2]
        )
        if not disc_ok:
            all_discriminants_ok = False
            violations += 1

        js = [
            (1728 * 4 * pow(A_list[i], 3, p) * pow(discs[i], -1, p)) % p
            for i in range(3)
        ]
        j_ok = all(jv == expected_j for jv in js)
        if not j_ok:
            all_j_invariants_ok = False
            violations += 1

        # Exact group orders |E_b(F_p)| and |E'_i(F_p)|
        Eb_pts = enumerate_curve(0, b, p)
        Eb_order = len(Eb_pts) + 1
        codomain_pts = [enumerate_curve(A_list[i], Bp, p) for i in range(3)]
        codomain_orders = [len(pts) + 1 for pts in codomain_pts]
        orders_equal = all(ord_i == Eb_order for ord_i in codomain_orders)
        if not orders_equal:
            all_orders_equal = False
            violations += 1

        # Verify explicit isomorphisms iota_i(x, y) = (beta^i * x, y) : E'_0 -> E'_i
        codomain_sets = [set(pts) for pts in codomain_pts]
        iso_ok_count = 0
        for i in (1, 2):
            scale = pow(beta, i, p)
            mapped = set()
            for x, y in codomain_pts[0]:
                pt_img = ((scale * x) % p, y)
                if pt_img in codomain_sets[i]:
                    mapped.add(pt_img)
                    iso_ok_count += 1
                else:
                    all_isos_ok = False
                    violations += 1
            if len(mapped) != len(codomain_pts[i]):
                all_isos_ok = False
                violations += 1
        total_iso_checks += iso_ok_count

        # Verify all 3 explicit Velu 3-isogenies psi_i : E_b -> E'_i
        velu_img_ok = 0
        velu_hom_ok = 0
        kernel_sizes_ok = True
        for i in range(3):
            xi = roots[i]
            Ai = A_list[i]
            # Check exact 3-torsion generator (xi, y0) via unreduced [3]P = O
            Pi = (xi, y0)
            if ec_mul_unreduced(3, Pi, 0, p) is not None or ec_mul_unreduced(1, Pi, 0, p) is None:
                kernel_sizes_ok = False
                all_velu_ok = False
                violations += 1
            ker_count = 1  # point at infinity O
            for P in Eb_pts:
                Q = velu_3_isogeny(P, xi, b, p)
                if Q is None:
                    ker_count += 1
                else:
                    if Q in codomain_sets[i]:
                        velu_img_ok += 1
                    else:
                        all_velu_ok = False
                        violations += 1
            if ker_count != 3:
                kernel_sizes_ok = False
                all_velu_ok = False
                violations += 1

            # Check homomorphism psi_i(P + Q) = psi_i(P) + psi_i(Q) on deterministic pairs
            npts = len(Eb_pts)
            for s in range(HOM_SAMPLES):
                h1 = hashlib.sha256(f"T-8410:{p}:{i}:P:{s}".encode("ascii")).digest()
                h2 = hashlib.sha256(f"T-8410:{p}:{i}:Q:{s}".encode("ascii")).digest()
                P = Eb_pts[int.from_bytes(h1, "big") % npts]
                Q = Eb_pts[int.from_bytes(h2, "big") % npts]
                PQ = ec_add(P, Q, 0, p)
                lhs = velu_3_isogeny(PQ, xi, b, p)
                rhs = ec_add(
                    velu_3_isogeny(P, xi, b, p),
                    velu_3_isogeny(Q, xi, b, p),
                    Ai,
                    p,
                )
                if lhs == rhs:
                    velu_hom_ok += 1
                else:
                    all_velu_ok = False
                    violations += 1

        total_velu_img_checks += velu_img_ok
        total_velu_hom_checks += velu_hom_ok

        pref = f"p{p}"
        out[f"{pref}_prime_1mod3_ok"] = prime_ok
        out[f"{pref}_beta"] = beta
        out[f"{pref}_x0"] = x0
        out[f"{pref}_A0"] = A_list[0]
        out[f"{pref}_A1"] = A_list[1]
        out[f"{pref}_A2"] = A_list[2]
        out[f"{pref}_B_prime"] = Bp
        out[f"{pref}_disc_mod_p"] = expected_disc
        out[f"{pref}_j_mod_p"] = expected_j
        out[f"{pref}_E_b_order"] = Eb_order
        out[f"{pref}_E_prime_0_order"] = codomain_orders[0]
        out[f"{pref}_E_prime_1_order"] = codomain_orders[1]
        out[f"{pref}_E_prime_2_order"] = codomain_orders[2]
        out[f"{pref}_all_3_orders_equal_ok"] = orders_equal
        out[f"{pref}_disc_and_j_ok"] = disc_ok and j_ok
        out[f"{pref}_iso_point_checks_ok"] = iso_ok_count
        out[f"{pref}_velu_img_checks_ok"] = velu_img_ok
        out[f"{pref}_velu_hom_checks_ok"] = velu_hom_ok
        out[f"{pref}_kernels_order3_ok"] = kernel_sizes_ok

    out["all_primes_ok"] = all_primes_ok
    out["all_beta_ok"] = all_beta_ok
    out["all_roots_and_A_rotation_ok"] = all_roots_ok
    out["all_3_codomains_distinct_ok"] = all_codomains_distinct
    out["all_discriminants_ok"] = all_discriminants_ok
    out["all_j_invariants_ok"] = all_j_invariants_ok
    out["all_orders_equal_ok"] = all_orders_equal
    out["all_codomain_isomorphisms_ok"] = all_isos_ok
    out["all_velu_isogenies_ok"] = all_velu_ok
    out["total_iso_checks_ok"] = total_iso_checks
    out["total_velu_img_checks_ok"] = total_velu_img_checks
    out["total_velu_hom_checks_ok"] = total_velu_hom_checks
    out["ok"] = (
        violations == 0
        and all_primes_ok
        and all_beta_ok
        and all_roots_ok
        and all_codomains_distinct
        and all_discriminants_ok
        and all_j_invariants_ok
        and all_orders_equal
        and all_isos_ok
        and all_velu_ok
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8410 beta-conjugate 3-torsion invariance & 3-isogeny codomain verifier.")
    print(f"iso_checks={total_iso_checks}, velu_img={total_velu_img_checks}, velu_hom={total_velu_hom_checks}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
