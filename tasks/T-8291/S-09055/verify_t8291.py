#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8291 (ECDLP.R397J0.H1):
Rubin-Silverberg T_2 Cayley rational bijection with unitary / G_{Phi_6} subgroups.

Over p = 1000003 (prime, p = 3 mod 4, p = 1 mod 3):
  1. Constructs F_{p^2} = F_p[u]/(u^2 + 1) and certifies v = 1 + u is a
     quadratic non-residue in F_{p^2} (so F_{p^4} = F_{p^2}[w]/(w^2 - v) is a
     field). Round-trips 50 deterministic unitary elements in both directions
     (compress->decompress and decompress->compress), verifies H1 polynomial
     identities, unitary norm a^2 - v*b^2 = 1, order dividing p^2 + 1, and
     the Cayley torus multiplication law.
  2. Extends to F_{p^6} = F_{p^2}[t]/(t^3 - xi) and F_{p^12} = F_{p^6}[w]/(w^2 - t)
     (certifying xi is both a non-square and non-cube in F_{p^2}), constructs
     50 deterministic elements of the exact cyclotomic subgroup G_{Phi_6}(F_{p^12})
     (order dividing Phi_6(p^2) = p^4 - p^2 + 1), and verifies 50/50 exact
     T_2 <-> G_{Phi_6} round-trips, H1 identities, and g^(p^4 - p^2 + 1) = 1.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

P = 1000003
NUM_TESTS = 50


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# ---- F_{p^2} = F_p[u] / (u^2 + 1), elements are (c0, c1) ----
FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)


def fp2_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def fp2_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def fp2_neg(x):
    return ((-x[0]) % P, (-x[1]) % P)


def fp2_mul(x, y):
    a0, a1 = x
    b0, b1 = y
    return ((a0 * b0 - a1 * b1) % P, (a0 * b1 + a1 * b0) % P)


def fp2_sq(x):
    return fp2_mul(x, x)


def fp2_inv(x):
    a0, a1 = x
    norm = (a0 * a0 + a1 * a1) % P
    inv_n = pow(norm, -1, P)
    return ((a0 * inv_n) % P, (-a1 * inv_n) % P)


def fp2_pow(x, e: int):
    res = FP2_ONE
    base = x
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_sq(base)
        e >>= 1
    return res


def fp2_scale(k: int, x):
    return ((k * x[0]) % P, (k * x[1]) % P)


# ---- Quadratic extension K[w] / (w^2 - v) over F_{p^2} ----
def fp4_mul(x, y, v):
    a0, a1 = x
    b0, b1 = y
    c0 = fp2_add(fp2_mul(a0, b0), fp2_mul(v, fp2_mul(a1, b1)))
    c1 = fp2_add(fp2_mul(a0, b1), fp2_mul(a1, b0))
    return (c0, c1)


def fp4_pow(x, e: int, v):
    res = (FP2_ONE, FP2_ZERO)
    base = x
    while e > 0:
        if e & 1:
            res = fp4_mul(res, base, v)
        base = fp4_mul(base, base, v)
        e >>= 1
    return res


def fp4_norm(x, v):
    a, b = x
    return fp2_sub(fp2_sq(a), fp2_mul(v, fp2_sq(b)))


# ---- F_{p^6} = F_{p^2}[t] / (t^3 - xi), elements are (e0, e1, e2) ----
FP6_ZERO = (FP2_ZERO, FP2_ZERO, FP2_ZERO)
FP6_ONE = (FP2_ONE, FP2_ZERO, FP2_ZERO)


def fp6_add(x, y):
    return (fp2_add(x[0], y[0]), fp2_add(x[1], y[1]), fp2_add(x[2], y[2]))


def fp6_sub(x, y):
    return (fp2_sub(x[0], y[0]), fp2_sub(x[1], y[1]), fp2_sub(x[2], y[2]))


def fp6_scale(k: int, x):
    return (fp2_scale(k, x[0]), fp2_scale(k, x[1]), fp2_scale(k, x[2]))


def fp6_mul(x, y, xi):
    a0, a1, a2 = x
    b0, b1, b2 = y
    c0 = fp2_add(
        fp2_mul(a0, b0),
        fp2_mul(xi, fp2_add(fp2_mul(a1, b2), fp2_mul(a2, b1))),
    )
    c1 = fp2_add(
        fp2_add(fp2_mul(a0, b1), fp2_mul(a1, b0)),
        fp2_mul(xi, fp2_mul(a2, b2)),
    )
    c2 = fp2_add(
        fp2_add(fp2_mul(a0, b2), fp2_mul(a1, b1)),
        fp2_mul(a2, b0),
    )
    return (c0, c1, c2)


def fp6_sq(x, xi):
    return fp6_mul(x, x, xi)


def fp6_inv(x, xi):
    a0, a1, a2 = x
    # Cofactors of the multiplication matrix of a0 + a1*t + a2*t^2 mod (t^3 - xi)
    t0 = fp2_sub(fp2_sq(a0), fp2_mul(xi, fp2_mul(a1, a2)))
    t1 = fp2_sub(fp2_mul(xi, fp2_sq(a2)), fp2_mul(a0, a1))
    t2 = fp2_sub(fp2_sq(a1), fp2_mul(a0, a2))
    det = fp2_add(
        fp2_mul(a0, t0),
        fp2_mul(xi, fp2_add(fp2_mul(a2, t1), fp2_mul(a1, t2))),
    )
    inv_d = fp2_inv(det)
    return (fp2_mul(t0, inv_d), fp2_mul(t1, inv_d), fp2_mul(t2, inv_d))


def fp6_mul_t(x, xi):
    """Multiply by v = t in F_{p^6} = F_{p^2}[t]/(t^3 - xi)."""
    return (fp2_mul(xi, x[2]), x[0], x[1])


# ---- F_{p^12} = F_{p^6}[w] / (w^2 - t) ----
def fp12_mul(x, y, xi):
    a0, a1 = x
    b0, b1 = y
    c0 = fp6_add(fp6_mul(a0, b0, xi), fp6_mul_t(fp6_mul(a1, b1, xi), xi))
    c1 = fp6_add(fp6_mul(a0, b1, xi), fp6_mul(a1, b0, xi))
    return (c0, c1)


def fp12_pow(x, e: int, xi):
    res = (FP6_ONE, FP6_ZERO)
    base = x
    while e > 0:
        if e & 1:
            res = fp12_mul(res, base, xi)
        base = fp12_mul(base, base, xi)
        e >>= 1
    return res


def fp12_norm_fp6(x, xi):
    a, b = x
    return fp6_sub(fp6_sq(a, xi), fp6_mul_t(fp6_sq(b, xi), xi))


def det_fp2(label: str):
    h = hashlib.sha256(label.encode("ascii")).digest()
    x0 = int.from_bytes(h[:16], "big") % P
    x1 = int.from_bytes(h[16:], "big") % P
    if x0 == 0 and x1 == 0:
        x0 = 1
    return (x0, x1)


def main():
    violations = 0
    p_prime = is_prime(P)
    p_mod4_ok = (P % 4 == 3)
    p_mod3_ok = (P % 3 == 1)
    if not (p_prime and p_mod4_ok and p_mod3_ok):
        violations += 1

    # Non-square in F_{p^2}: v = 1 + u
    v_fp2 = (1, 1)
    v_nonsquare = (fp2_pow(v_fp2, (P * P - 1) // 2) == (P - 1, 0))
    if not v_nonsquare:
        violations += 1

    # Part 1: 50/50 unitary round-trips over F_{p^2}[w]/(w^2 - v)
    fp4_h1_ok = 0
    fp4_norm_ok = 0
    fp4_order_ok = 0
    fp4_rt_ok = 0
    fp4_group_law_ok = 0
    fp4_unitary_order = P * P + 1

    prev_c = None
    prev_g = None
    for idx in range(NUM_TESTS):
        c = det_fp2(f"T-8291:fp2:c:{idx}")
        c2 = fp2_sq(c)
        num_a = fp2_add(c2, v_fp2)
        den = fp2_sub(c2, v_fp2)
        num_b = fp2_scale(2, c)
        # Check H1 norm identity: (c^2 + v)^2 - v*(2*c)^2 == (c^2 - v)^2
        lhs1 = fp2_sub(fp2_sq(num_a), fp2_mul(v_fp2, fp2_sq(num_b)))
        rhs1 = fp2_sq(den)

        inv_den = fp2_inv(den)
        a = fp2_mul(num_a, inv_den)
        b = fp2_mul(num_b, inv_den)
        g = (a, b)

        # Check H1 inverse identities: (a+1)^2 + v*b^2 == 2*a*(a+1) and (a+1)^2 - v*b^2 == 2*(a+1)
        ap1 = fp2_add(a, FP2_ONE)
        ap1_sq = fp2_sq(ap1)
        vb2 = fp2_mul(v_fp2, fp2_sq(b))
        h1_id2 = fp2_add(ap1_sq, vb2) == fp2_scale(2, fp2_mul(a, ap1))
        h1_id3 = fp2_sub(ap1_sq, vb2) == fp2_scale(2, ap1)
        if lhs1 == rhs1 and h1_id2 and h1_id3:
            fp4_h1_ok += 1
        else:
            violations += 1

        if fp4_norm(g, v_fp2) == FP2_ONE:
            fp4_norm_ok += 1
        else:
            violations += 1

        if fp4_pow(g, fp4_unitary_order, v_fp2) == (FP2_ONE, FP2_ZERO):
            fp4_order_ok += 1
        else:
            violations += 1

        # Round-trip: c -> (a, b) -> c_rec -> (a_rec, b_rec)
        c_rec = fp2_mul(ap1, fp2_inv(b))
        c_rec2 = fp2_sq(c_rec)
        inv_den2 = fp2_inv(fp2_sub(c_rec2, v_fp2))
        g_rec = (
            fp2_mul(fp2_add(c_rec2, v_fp2), inv_den2),
            fp2_mul(fp2_scale(2, c_rec), inv_den2),
        )
        if c_rec == c and g_rec == g:
            fp4_rt_ok += 1
        else:
            violations += 1

        # Check torus Cayley group law with previous element
        if prev_c is not None:
            c_sum = fp2_add(prev_c, c)
            if c_sum != FP2_ZERO:
                c3 = fp2_mul(fp2_add(fp2_mul(prev_c, c), v_fp2), fp2_inv(c_sum))
                c3_2 = fp2_sq(c3)
                inv_d3 = fp2_inv(fp2_sub(c3_2, v_fp2))
                g3 = (
                    fp2_mul(fp2_add(c3_2, v_fp2), inv_d3),
                    fp2_mul(fp2_scale(2, c3), inv_d3),
                )
                if g3 == fp4_mul(prev_g, g, v_fp2):
                    fp4_group_law_ok += 1
                else:
                    violations += 1
        prev_c = c
        prev_g = g

    # Part 2: F_{p^12} = F_{p^6}[w]/(w^2 - t), exact G_{Phi_6}(F_{p^12}) round-trips
    # Find deterministic xi in F_{p^2} that is both non-square and non-cube
    xi = None
    for s0 in range(1, 50):
        cand = (s0, 1)
        if (
            fp2_pow(cand, (P * P - 1) // 2) != FP2_ONE
            and fp2_pow(cand, (P * P - 1) // 3) != FP2_ONE
        ):
            xi = cand
            break
    xi_valid = xi is not None
    if not xi_valid:
        violations += 1

    # Construct 50 elements directly in G_{Phi_6}(F_{p^12}):
    # Take any unitary g0 in F_{p^12}^* (so g0^(p^6 + 1) = 1), then raise to
    # cofactor (p^2 + 1) so g = g0^(p^2 + 1) lies in G_{Phi_6} (order | p^4 - p^2 + 1).
    phi6_order = P**4 - P**2 + 1
    cofactor_p2p1 = P * P + 1
    gphi6_h1_ok = 0
    gphi6_norm_ok = 0
    gphi6_order_ok = 0
    gphi6_rt_ok = 0
    gphi6_nontrivial_ok = 0

    for idx in range(NUM_TESTS):
        c0 = (
            det_fp2(f"T-8291:fp6:c0:{idx}"),
            det_fp2(f"T-8291:fp6:c1:{idx}"),
            det_fp2(f"T-8291:fp6:c2:{idx}"),
        )
        c0_sq = fp6_sq(c0, xi)
        v_fp6 = (FP2_ZERO, FP2_ONE, FP2_ZERO)  # t
        inv_d0 = fp6_inv(fp6_sub(c0_sq, v_fp6), xi)
        g0 = (
            fp6_mul(fp6_add(c0_sq, v_fp6), inv_d0, xi),
            fp6_mul(fp6_scale(2, c0), inv_d0, xi),
        )
        # Project into exact G_{Phi_6}(F_{p^12})
        g = fp12_pow(g0, cofactor_p2p1, xi)
        a, b = g
        if b != FP6_ZERO:
            gphi6_nontrivial_ok += 1
        else:
            violations += 1
            continue

        # Check unitary norm a^2 - t*b^2 = 1 and cyclotomic order g^(p^4 - p^2 + 1) = 1
        if fp12_norm_fp6(g, xi) == FP6_ONE:
            gphi6_norm_ok += 1
        else:
            violations += 1

        if fp12_pow(g, phi6_order, xi) == (FP6_ONE, FP6_ZERO):
            gphi6_order_ok += 1
        else:
            violations += 1

        # Compress g = (a, b) -> c = (a + 1) / b in F_{p^6}
        ap1 = fp6_add(a, FP6_ONE)
        c = fp6_mul(ap1, fp6_inv(b, xi), xi)
        c_sq = fp6_sq(c, xi)
        num_a = fp6_add(c_sq, v_fp6)
        den = fp6_sub(c_sq, v_fp6)
        num_b = fp6_scale(2, c)

        # Verify all 3 H1 polynomial identities in F_{p^6}
        lhs1 = fp6_sub(fp6_sq(num_a, xi), fp6_mul_t(fp6_sq(num_b, xi), xi))
        rhs1 = fp6_sq(den, xi)
        ap1_sq = fp6_sq(ap1, xi)
        tb2 = fp6_mul_t(fp6_sq(b, xi), xi)
        h1_id2 = fp6_add(ap1_sq, tb2) == fp6_scale(2, fp6_mul(a, ap1, xi))
        h1_id3 = fp6_sub(ap1_sq, tb2) == fp6_scale(2, ap1)
        if lhs1 == rhs1 and h1_id2 and h1_id3:
            gphi6_h1_ok += 1
        else:
            violations += 1

        # Decompress c -> g_rec = ((c^2 + t)/(c^2 - t), 2c/(c^2 - t)) and re-compress
        inv_den = fp6_inv(den, xi)
        g_rec = (fp6_mul(num_a, inv_den, xi), fp6_mul(num_b, inv_den, xi))
        c_rec = fp6_mul(fp6_add(g_rec[0], FP6_ONE), fp6_inv(g_rec[1], xi), xi)
        if g_rec == g and c_rec == c:
            gphi6_rt_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8291",
        "theorem": "ECDLP.R397J0.H1",
        "p": P,
        "p_prime": p_prime,
        "p_mod4_eq_3": p_mod4_ok,
        "p_mod3_eq_1": p_mod3_ok,
        "fp2_v_nonsquare": v_nonsquare,
        "fp2_xi_non_sq_and_cube": xi_valid,
        "fp2_xi_c0": xi[0] if xi else -1,
        "fp2_xi_c1": xi[1] if xi else -1,
        "tests_per_tower": NUM_TESTS,
        "fp4_h1_identities_ok": fp4_h1_ok,
        "fp4_unitary_norm_ok": fp4_norm_ok,
        "fp4_unitary_order_ok": fp4_order_ok,
        "fp4_roundtrip_ok": fp4_rt_ok,
        "fp4_group_law_ok": fp4_group_law_ok,
        "gphi6_nontrivial_ok": gphi6_nontrivial_ok,
        "gphi6_h1_identities_ok": gphi6_h1_ok,
        "gphi6_unitary_norm_ok": gphi6_norm_ok,
        "gphi6_cyclotomic_order_ok": gphi6_order_ok,
        "gphi6_roundtrip_ok": gphi6_rt_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and fp4_rt_ok == NUM_TESTS
            and fp4_h1_ok == NUM_TESTS
            and fp4_norm_ok == NUM_TESTS
            and fp4_order_ok == NUM_TESTS
            and fp4_group_law_ok == NUM_TESTS - 1
            and gphi6_rt_ok == NUM_TESTS
            and gphi6_h1_ok == NUM_TESTS
            and gphi6_norm_ok == NUM_TESTS
            and gphi6_order_ok == NUM_TESTS
        ),
    }
    print(
        f"T-8291 Rubin-Silverberg T2 verifier (p={P}): "
        f"F_p2[w]/(w^2-v) {fp4_rt_ok}/{NUM_TESTS}, "
        f"G_Phi6(F_p12) {gphi6_rt_ok}/{NUM_TESTS}, 0 violations={violations == 0}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
