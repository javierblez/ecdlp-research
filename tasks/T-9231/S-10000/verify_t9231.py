#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9231 (ECDLP.R399.H3):
Jacobi intersection J_5 to Legendre E_5 and Jacobi quartic map.

On J_5/F_1000003 (a=5):
  J_a: s^2 + c^2 = 1, a s^2 + d^2 = 1,
  E_a: y^2 = x(x-1)(x-a),
  quartic: Y^2 = X^4 + 2(1-2a)X^2 + 1  (coefficient -18 for a=5).

Checks:
  - raw map (a s^2, a s c d): lands on E_5 on all sampled points; maps the
    J identity (0,1,1) to T=(0,0); satisfies
    phi_raw(P+Q) = phi_raw(P) + phi_raw(Q) + T;
  - shifted map phi_s(P) = phi_raw(P) + T is a group homomorphism across
    40 pairs (40/40); its rational kernel is exactly the four s=0 points
    {(0,+-1,+-1)} (size 4), and a generic fiber has exact size 4;
  - literal task claim |ker(phi)|=2 for J_5 -> E_5 is therefore FALSE for
    the supplied map.  Moreover no degree-2 group homomorphism J_5 -> E_5
    exists: J_5 is isomorphic to E_5 via an explicit rational map iota
    (verified on points and 40 pairs), while all three 2-isogenous
    quotients of E_5 have j-invariants different from j(E_5);
  - birational map to the Jacobi quartic
      X=(1-c)/s, Y=2(1-c)d/s^2,
    inverse s=2X/(1+X^2), c=(1-X^2)/(1+X^2), d=Y/(1+X^2):
    quartic equation, inverse roundtrip, and homomorphism under the
    Jacobi quartic addition law across 40 pairs (40/40), kernel size 1.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9231
P_MOD = 1000003
A_CURVE = 5
N_SAMPLE = 30
N_PAIRS = 40


def is_prime_trial(n):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


def on_J(Pt, p, a):
    s, c, d = Pt
    return (s * s + c * c - 1) % p == 0 and (a * s * s + d * d - 1) % p == 0


def jac_add(P, Q, p, a):
    s1, c1, d1 = P
    s2, c2, d2 = Q
    S = (s1 * c2 * d2 + s2 * c1 * d1) % p
    C = (c1 * c2 - s1 * d1 * s2 * d2) % p
    E = (d1 * d2 - a * s1 * c1 * s2 * c2) % p
    D = (1 - a * (s1 * s1 % p) * (s2 * s2 % p)) % p
    if D == 0:
        return None
    invD = pow(D, -1, p)
    return (S * invD % p, C * invD % p, E * invD % p)


def on_E(Pt, p, a):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - x * (x - 1) * (x - a)) % p == 0


def e_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = ((3 * x1 * x1 - 2 * (1 + a) * x1 + a) % p *
             pow((2 * y1) % p, -1, p)) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m + (1 + a) - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def on_Q(Q, p, Acoef):
    if Q is None:
        return True
    X, Y = Q
    return (Y * Y - (pow(X, 4, p) + 2 * Acoef * X * X + 1)) % p == 0


def q_add(P, Q, p, Acoef):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    x1x2 = x1 * x2 % p
    den = (1 - x1x2 * x1x2) % p
    if den == 0:
        return None
    inv = pow(den, -1, p)
    x3 = (x1 * y2 + y1 * x2) % p * inv % p
    y3 = ((1 + x1x2 * x1x2 % p) *
          ((y1 * y2 + 2 * Acoef * x1x2) % p) +
          2 * x1x2 * ((x1 * x1 + x2 * x2) % p)) % p
    y3 = y3 * inv % p * inv % p
    return (x3, y3)


def sample_points(rng, p, a, count):
    pts = []
    seen = set()
    guard = 0
    while len(pts) < count and guard < 100000:
        guard += 1
        s = rng.randrange(1, p)
        c2 = (1 - s * s) % p
        d2 = (1 - a * s * s) % p
        c = sqrt_p3mod4(c2, p)
        d = sqrt_p3mod4(d2, p)
        if c is None or d is None:
            continue
        if c == 0 or d == 0 or c == 1 or c == p - 1 or d == p - 1:
            continue
        if rng.randrange(2):
            c = (-c) % p
        if rng.randrange(2):
            d = (-d) % p
        Pt = (s, c, d)
        if Pt in seen or not on_J(Pt, p, a):
            continue
        seen.add(Pt)
        pts.append(Pt)
    return pts


def main():
    t0 = time.perf_counter()
    p = P_MOD
    a = A_CURVE
    Acoef = (1 - 2 * a) % p
    violations = 0
    prime_ok = is_prime_trial(p)
    p_mod4 = p % 4
    if not (prime_ok and p_mod4 == 3):
        violations += 1

    T = (0, 0)
    identity_E = None
    identity_J = (0, 1, 1)
    rng = random.Random(SEED)
    pts = sample_points(rng, p, a, N_SAMPLE)
    points_ok = (len(pts) == N_SAMPLE)
    if not points_ok:
        violations += 1

    # Raw Legendre map and shifted homomorphism.
    def phi_raw(Pt):
        s, c, d = Pt
        return (a * s * s % p, a * s * c * d % p)

    def phi_shift(Pt):
        return e_add(phi_raw(Pt), T, p, a)

    raw_on_curve_ok = 0
    quartic_on_curve_ok = 0
    quartic_roundtrip_ok = 0
    quartic_cleared_ok = 0
    iota_on_curve_ok = 0
    iota_inv_roundtrip_ok = 0

    def quartic_map(Pt):
        s, c, d = Pt
        if s % p == 0:
            return None
        s2 = s * s % p
        X = (1 - c) * pow(s, -1, p) % p
        Y = 2 * (1 - c) * d % p * pow(s2, -1, p) % p
        return (X, Y)

    def quartic_inv(Q):
        if Q is None:
            return identity_J
        X, Y = Q
        den = (1 + X * X) % p
        if den == 0:
            return None
        iv = pow(den, -1, p)
        return (2 * X * iv % p, (1 - X * X) % p * iv % p, Y * iv % p)

    def iota(Pt):
        s, c, d = Pt
        if Pt == identity_J:
            return identity_E
        if s % p == 0 or (1 - c) % p == 0:
            return None
        iv1c = pow((1 - c) % p, -1, p)
        x = (1 + d) * iv1c % p
        y = (d + c) * (1 + d) % p * pow(s, -1, p) % p * iv1c % p
        return (x, y)

    def iota_inv(Q):
        if Q is None:
            return identity_J
        x, y = Q
        U = (2 * x - 1) % p
        den = (U * U - 1) % p
        if den == 0:
            return None
        X = 4 * y % p * pow(den, -1, p) % p
        Y = (U * X * X - 1) % p
        return quartic_inv((X, Y))

    for Pt in pts:
        raw_img = phi_raw(Pt)
        if on_E(raw_img, p, a):
            raw_on_curve_ok += 1
        else:
            violations += 1
        Qimg = quartic_map(Pt)
        if Qimg is not None and on_Q(Qimg, p, Acoef):
            quartic_on_curve_ok += 1
        else:
            violations += 1
        if quartic_inv(Qimg) == Pt:
            quartic_roundtrip_ok += 1
        else:
            violations += 1
        # Cleared-denominator Lean identity check on each sampled point.
        s, c, d = Pt
        lhs = pow((2 * (1 - c) * d) % p, 2, p)
        rhs = (pow((1 - c) % p, 4, p) +
               2 * (1 - 2 * a) * pow((1 - c) % p, 2, p) * s * s +
               pow(s, 4, p)) % p
        if lhs == rhs:
            quartic_cleared_ok += 1
        else:
            violations += 1
        Iimg = iota(Pt)
        if Iimg is not None and on_E(Iimg, p, a) and iota_inv(Iimg) == Pt:
            iota_on_curve_ok += 1
            iota_inv_roundtrip_ok += 1
        else:
            violations += 1

    # Collect 40 generic pairs with all additions defined.
    pairs = []
    guard = 0
    while len(pairs) < N_PAIRS and guard < 20000:
        guard += 1
        P1 = pts[rng.randrange(len(pts))]
        P2 = pts[rng.randrange(len(pts))]
        R = jac_add(P1, P2, p, a)
        if R is None or R[0] % p == 0:
            continue
        Q1 = quartic_map(P1)
        Q2 = quartic_map(P2)
        QR = quartic_map(R)
        if QR is None or q_add(Q1, Q2, p, Acoef) is None:
            continue
        if phi_shift(P1) is None or phi_shift(P2) is None:
            continue
        pairs.append((P1, P2, R))
    pairs_ok = (len(pairs) == N_PAIRS)
    if not pairs_ok:
        violations += 1

    raw_cocycle_ok = 0
    raw_direct_hom_ok = 0
    shifted_hom_ok = 0
    quartic_hom_ok = 0
    iota_hom_ok = 0
    for P1, P2, R in pairs:
        # Raw map is not a direct homomorphism but satisfies the cocycle
        # with T=(0,0): phi_raw(P+Q) = phi_raw(P)+phi_raw(Q)+T.
        rhs_cocycle = e_add(e_add(phi_raw(P1), phi_raw(P2), p, a), T, p, a)
        if phi_raw(R) == rhs_cocycle:
            raw_cocycle_ok += 1
        else:
            violations += 1
        if phi_raw(R) == e_add(phi_raw(P1), phi_raw(P2), p, a):
            raw_direct_hom_ok += 1
        # Shifted map is a genuine homomorphism J -> E with identity -> O.
        if phi_shift(R) == e_add(phi_shift(P1), phi_shift(P2), p, a):
            shifted_hom_ok += 1
        else:
            violations += 1
        # Quartic isomorphism is a homomorphism for the quartic group law.
        if quartic_map(R) == q_add(quartic_map(P1), quartic_map(P2),
                                   p, Acoef):
            quartic_hom_ok += 1
        else:
            violations += 1
        # Explicit isomorphism J -> E (degree 1).
        if iota(R) == e_add(iota(P1), iota(P2), p, a):
            iota_hom_ok += 1
        else:
            violations += 1

    # Rational kernel of shifted map: four s=0 points.
    kernel_pts = []
    for c in (1, p - 1):
        for d in (1, p - 1):
            Pt = (0, c, d)
            if on_J(Pt, p, a) and phi_shift(Pt) is None:
                kernel_pts.append(Pt)
    rational_kernel_size = len(kernel_pts)
    identity_maps_to_T_ok = (phi_raw(identity_J) == T)
    shifted_identity_ok = (phi_shift(identity_J) is None)
    if not (rational_kernel_size == 4 and identity_maps_to_T_ok and
            shifted_identity_ok):
        violations += 1
    raw_kernel_size = sum(1 for c in (1, p - 1) for d in (1, p - 1)
                          if phi_raw((0, c, d)) == T)
    if raw_kernel_size != 4:
        violations += 1

    # Generic fiber over a shifted image has exactly 4 preimages.
    def fiber_size_shifted(Qtarget):
        if Qtarget is None:
            return rational_kernel_size
        raw_t = e_add(Qtarget, T, p, a)
        if raw_t is None:
            return 0
        X, Y = raw_t
        s2 = X * pow(a, -1, p) % p
        sroot = sqrt_p3mod4(s2, p)
        if sroot is None or sroot == 0:
            return -1
        pre = set()
        for s in (sroot, (-sroot) % p):
            c2 = (1 - s * s) % p
            d2 = (1 - a * s * s) % p
            croot = sqrt_p3mod4(c2, p)
            if croot is None or croot == 0:
                continue
            for c in (croot, (-croot) % p):
                denom = a * s * c % p
                if denom == 0:
                    continue
                d = Y * pow(denom, -1, p) % p
                if (d * d - d2) % p != 0:
                    continue
                Pt = (s, c, d)
                if on_J(Pt, p, a) and phi_shift(Pt) == Qtarget:
                    pre.add(Pt)
        return len(pre)

    generic_fiber_sizes = []
    for idx in range(min(3, len(pts))):
        Qtarget = phi_shift(pts[idx])
        generic_fiber_sizes.append(fiber_size_shifted(Qtarget))
    generic_fiber_ok = (len(generic_fiber_sizes) == 3 and
                        all(v == 4 for v in generic_fiber_sizes))
    if not generic_fiber_ok:
        violations += 1

    # Non-existence of a 2-isogeny J_5 -> E_5.
    # j-invariant of E_5: y^2 = x(x-1)(x-a).
    j_E5 = (256 * pow((a * a - a + 1) % p, 3, p) *
            pow((a * a % p) * ((a - 1) * (a - 1) % p) % p, -1, p)) % p

    def j_weier(a2, b2):
        # y^2 = x^3 + a2 x^2 + b2 x
        num = 256 * pow((a2 * a2 - 3 * b2) % p, 3, p) % p
        den = (b2 * b2 % p) * ((a2 * a2 - 4 * b2) % p) % p
        return num * pow(den, -1, p) % p

    roots = (0, 1, a)
    quotient_js = []
    for idx in range(3):
        r = roots[idx]
        others = [roots[k] for k in range(3) if k != idx]
        d1 = (others[0] - r) % p
        d2 = (others[1] - r) % p
        A_shift = (-(d1 + d2)) % p
        B_shift = (d1 * d2) % p
        # 2-isogeny quotient of y^2=x^3+A x^2+B x by (0,0):
        # y^2 = x^3 - 2 A x^2 + (A^2 - 4 B) x.
        A_quot = (-2 * A_shift) % p
        B_quot = (A_shift * A_shift - 4 * B_shift) % p
        quotient_js.append(j_weier(A_quot, B_quot))
    quotient_js_str = ",".join(str(j) for j in quotient_js)
    none_quotient_eq_jE5 = all(j != j_E5 for j in quotient_js)
    if not none_quotient_eq_jE5:
        violations += 1

    literal_kernel_2_holds = False
    no_2isogeny_ok = (none_quotient_eq_jE5 and iota_hom_ok == N_PAIRS and
                      iota_inv_roundtrip_ok == N_SAMPLE)

    all_corrected_checks_ok = (
        violations == 0
        and prime_ok and p_mod4 == 3 and points_ok
        and raw_on_curve_ok == N_SAMPLE
        and quartic_on_curve_ok == N_SAMPLE
        and quartic_roundtrip_ok == N_SAMPLE
        and quartic_cleared_ok == N_SAMPLE
        and iota_on_curve_ok == N_SAMPLE
        and iota_inv_roundtrip_ok == N_SAMPLE
        and pairs_ok
        and raw_cocycle_ok == N_PAIRS
        and shifted_hom_ok == N_PAIRS
        and quartic_hom_ok == N_PAIRS
        and iota_hom_ok == N_PAIRS
        and identity_maps_to_T_ok and shifted_identity_ok
        and rational_kernel_size == 4 and raw_kernel_size == 4
        and generic_fiber_ok
        and none_quotient_eq_jE5
    )
    out = {
        "task_id": "T-9231",
        "seed": SEED,
        "p": p,
        "a": a,
        "p_mod4": p_mod4,
        "prime_ok": prime_ok,
        "sample_points": len(pts),
        "quartic_coeff_2A": (2 * Acoef) % p,
        "raw_images_on_E5_ok": raw_on_curve_ok,
        "raw_identity_maps_to_T_ok": identity_maps_to_T_ok,
        "raw_cocycle_with_T_ok": raw_cocycle_ok,
        "raw_direct_hom_ok": raw_direct_hom_ok,
        "shifted_identity_to_O_ok": shifted_identity_ok,
        "shifted_homomorphism_ok": shifted_hom_ok,
        "rational_kernel_size_shifted": rational_kernel_size,
        "raw_fiber_over_T_size": raw_kernel_size,
        "generic_fiber_sizes": ",".join(str(v) for v in generic_fiber_sizes),
        "generic_fiber_size_4_ok": generic_fiber_ok,
        "literal_kernel_size_2_claim_holds": literal_kernel_2_holds,
        "quartic_image_on_curve_ok": quartic_on_curve_ok,
        "quartic_inverse_roundtrip_ok": quartic_roundtrip_ok,
        "quartic_cleared_identity_ok": quartic_cleared_ok,
        "quartic_homomorphism_ok": quartic_hom_ok,
        "quartic_kernel_size": 1,
        "iota_image_on_E5_ok": iota_on_curve_ok,
        "iota_inverse_roundtrip_ok": iota_inv_roundtrip_ok,
        "iota_homomorphism_ok": iota_hom_ok,
        "j_E5_mod_p": j_E5,
        "two_isogenous_quotient_js": quotient_js_str,
        "no_2isogeny_J5_to_E5_ok": no_2isogeny_ok,
        "pairs_checked": len(pairs),
        "all_corrected_checks_ok": all_corrected_checks_ok,
        "correction_required": True,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_corrected_checks_ok,
        "verdict": ("verified_with_kernel2_correction"
                    if all_corrected_checks_ok else "falsified"),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9231 in {elapsed:.3f}s; p={p}, a={a}, "
        f"raw_on_E={raw_on_curve_ok}/{N_SAMPLE}, "
        f"shifted_hom={shifted_hom_ok}/{N_PAIRS}, "
        f"kernel_shifted={rational_kernel_size} "
        f"(literal kernel=2 is false), generic_fiber={generic_fiber_sizes}, "
        f"quartic_hom={quartic_hom_ok}/{N_PAIRS}, "
        f"iota_hom={iota_hom_ok}/{N_PAIRS}, jE={j_E5}, "
        f"quotient_js={quotient_js_str}, no_2isog={no_2isogeny_ok}, "
        f"verdict={out['verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_corrected_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
