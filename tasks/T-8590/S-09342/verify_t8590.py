#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8590 (ECDLP.R376.H3):
harmonic (j=1728) and equianharmonic (j=0) Legendre fibers and CM automorphisms.

For p in {1009, 2029, 4099} (all p = 1 mod 3; note 1009,2029 are 1 mod 12
while 4099 = 7 mod 12):
  - verifies lambda in {-1, 2, 1/2} all satisfy B=-27(lambda+1)(lambda-2)(2lambda-1)=0,
    nonzero 4A^3+27B^2, and exact j = 1728 mod p;
  - verifies lambda = -omega (where omega is a primitive cube root of unity,
    omega^2+omega+1=0) satisfies lambda^2-lambda+1=0, A=0, lambda^2(lambda-1)^2=1,
    nonzero discriminant, and exact j = 0;
  - enumerates all affine points of each reduced curve and verifies the scaling
    automorphism action: for j=1728 harmonic curves the full geometric 4-fold
    automorphism group (4 F_p-rational automorphisms when p=1 mod 4; for
    p=4099=3 mod 4 the two F_p-rational ones plus the order-4 automorphism
    (x,y)->(-x,-i*y) over F_{p^2} with i^2=-1), and for the j=0 curve all 6
    F_p-rational scaling automorphisms (p=1 mod 3 gives 6 sixth roots of unity).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite check
only; no ECDLP complexity or security claim.
"""
import json
import time

PRIMES = (1009, 2029, 4099)


def is_prime(n):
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


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def find_root_neg1(p):
    for x in range(2, p):
        if (x * x + 1) % p == 0:
            return x
    return None


def find_cube_root_one(p):
    for x in range(2, p):
        if (x * x + x + 1) % p == 0:
            return x
    raise RuntimeError("no primitive cube root")


def coeff_AB(lam, p):
    P = (lam * lam - lam + 1) % p
    A = (-27 * P) % p
    B = (-27 * (2 * lam * lam * lam - 3 * lam * lam - 3 * lam + 2)) % p
    return A, B


def j_short(A, B, p):
    disc = (4 * pow(A, 3, p) + 27 * B * B) % p
    if disc == 0:
        return None, disc
    return (1728 * 4 * pow(A, 3, p) % p) * pow(disc, -1, p) % p, disc


def j_legendre(lam, p):
    num = pow((lam * lam - lam + 1) % p, 3, p)
    den = (lam * lam * (lam - 1) * (lam - 1)) % p
    if den == 0:
        return None
    return 256 * num % p * pow(den, -1, p) % p


def enumerate_affine(A, B, p, sqtab):
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + A * x + B) % p
        if rhs not in sqtab:
            continue
        y0 = sqtab[rhs]
        pts.append((x, y0))
        if y0 != 0:
            pts.append((x, p - y0))
    return pts


def scaling_automorphisms(A, B, p):
    """All u in F_p^* with (u^2 x, u^3 y) preserving y^2=x^3+Ax+B."""
    us = []
    for u in range(1, p):
        if (pow(u, 4, p) * A - A) % p == 0 and (pow(u, 6, p) * B - B) % p == 0:
            us.append(u)
    return us


def check_automorphisms_fp(A, B, p, pts, us):
    ok = 0
    checked = 0
    for u in us:
        u2 = u * u % p
        u3 = pow(u, 3, p)
        for x, y in pts:
            checked += 1
            X = u2 * x % p
            Y = u3 * y % p
            rhs = (pow(X, 3, p) + A * X + B) % p
            if (Y * Y) % p == rhs:
                ok += 1
    return ok, checked


def fmul2(u, v, p):
    # (a + b*i)(c + d*i) with i^2 = -1 in F_{p^2}
    a, b = u
    c, d = v
    return ((a * c - b * d) % p, (a * d + b * c) % p)


def check_order4_aut_fp2(A, B, p, pts):
    """For p = 3 mod 4 verify the F_{p^2}-rational automorphism
    phi_i(X,Y) = (-X, -i*Y) (i^2 = -1) maps every F_p point onto E over F_{p^2},
    has square negation (X,-Y), and fourth power identity.
    """
    ok = 0
    checked = 0
    for x, y in pts:
        checked += 1
        X = (-x) % p
        Y = (0, (-y) % p)  # -i*y
        lhs = fmul2(Y, Y, p)
        rhs = ((pow(X, 3, p) + A * X + B) % p, 0)
        on_curve = (lhs == rhs)
        # apply phi_i again: (-X, -i*Y)
        X2 = (-X) % p
        Y2 = fmul2((0, p - 1), Y, p)
        square_is_neg = (X2 == x and Y2 == ((-y) % p, 0))
        # third and fourth powers
        X3 = (-X2) % p
        Y3 = fmul2((0, p - 1), Y2, p)
        X4 = (-X3) % p
        Y4 = fmul2((0, p - 1), Y3, p)
        fourth_is_id = (X4 == x and Y4 == (y % p, 0))
        if on_curve and square_is_neg and fourth_is_id:
            ok += 1
    return ok, checked


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8590",
        "theorem": "ECDLP.R376.H3",
        "no_security_claim": True,
    }
    total_harmonic_cases = 0
    total_harmonic_j1728_ok = 0
    total_harmonic_aut4_ok = 0
    total_harmonic_aut_action_ok = 0
    total_harmonic_aut_action_checked = 0
    total_equianharmonic_cases = 0
    total_equianharmonic_j0_ok = 0
    total_equianharmonic_aut6_ok = 0
    total_equianharmonic_aut_action_ok = 0
    total_equianharmonic_aut_action_checked = 0

    for p in PRIMES:
        p_mod12 = p % 12
        p_mod4 = p % 4
        p_ok = is_prime(p) and (p % 3 == 1)
        if not p_ok:
            violations += 1
        sqtab = sqrt_table(p)
        i_root = find_root_neg1(p)
        omega = find_cube_root_one(p)
        inv2 = (p + 1) // 2
        harmonic_lambdas = [p - 1, 2, inv2]
        eq_lam = (-omega) % p

        i_exists_ok = (
            (i_root is not None and (i_root * i_root + 1) % p == 0)
            if p_mod4 == 1
            else (p_mod4 == 3)
        )
        roots_ok = (
            i_exists_ok
            and (omega * omega + omega + 1) % p == 0
            and pow(omega, 3, p) == 1
            and (eq_lam * eq_lam - eq_lam + 1) % p == 0
        )
        if not roots_ok:
            violations += 1

        h_cases = 0
        h_j_ok = 0
        h_aut4_ok = 0
        h_action_ok = 0
        h_action_checked = 0
        h_rational_aut_ok = 0

        for lam in harmonic_lambdas:
            h_cases += 1
            total_harmonic_cases += 1
            A, B = coeff_AB(lam, p)
            j_val, disc = j_short(A, B, p)
            j_leg = j_legendre(lam, p)
            j_target = 1728 % p
            B_fact = (-27 * (lam + 1) * (lam - 2) * (2 * lam - 1)) % p
            ok_j = (
                B == 0
                and B == B_fact
                and disc != 0
                and j_val == j_target
                and j_leg == j_target
            )
            if ok_j:
                h_j_ok += 1
                total_harmonic_j1728_ok += 1
            else:
                violations += 1

            pts = enumerate_affine(A, B, p, sqtab)
            us = scaling_automorphisms(A, B, p)
            expected_rat = 4 if p_mod4 == 1 else 2
            if len(us) == expected_rat:
                h_rational_aut_ok += 1
            else:
                violations += 1
            aok, achecked = check_automorphisms_fp(A, B, p, pts, us)
            h_action_ok += aok
            h_action_checked += achecked
            total_harmonic_aut_action_ok += aok
            total_harmonic_aut_action_checked += achecked
            if aok != achecked:
                violations += 1

            if p_mod4 == 1:
                # 4 rational scaling automorphisms = full geometric order 4
                if len(us) == 4 and aok == achecked:
                    h_aut4_ok += 1
                    total_harmonic_aut4_ok += 1
                else:
                    violations += 1
            else:
                # 2 rational + order-4 automorphism over F_{p^2}
                gok, gchecked = check_order4_aut_fp2(A, B, p, pts)
                if len(us) == 2 and aok == achecked and gok == gchecked and gchecked == len(pts):
                    h_aut4_ok += 1
                    total_harmonic_aut4_ok += 1
                else:
                    violations += 1

        # Equianharmonic lambda = -omega
        total_equianharmonic_cases += 1
        e_cases = 1
        e_j_ok = 0
        e_aut6_ok = 0
        e_action_ok = 0
        e_action_checked = 0
        A, B = coeff_AB(eq_lam, p)
        j_val, disc = j_short(A, B, p)
        j_leg = j_legendre(eq_lam, p)
        Qval = (eq_lam * eq_lam * (eq_lam - 1) * (eq_lam - 1)) % p
        ok_ej = (
            (eq_lam * eq_lam - eq_lam + 1) % p == 0
            and A == 0
            and Qval == 1
            and B != 0
            and disc != 0
            and j_val == 0
            and j_leg == 0
        )
        if ok_ej:
            e_j_ok = 1
            total_equianharmonic_j0_ok += 1
        else:
            violations += 1
        pts = enumerate_affine(A, B, p, sqtab)
        us = scaling_automorphisms(A, B, p)
        e_action_ok, e_action_checked = check_automorphisms_fp(A, B, p, pts, us)
        if len(us) == 6:
            e_aut6_ok = 1
            total_equianharmonic_aut6_ok += 1
        else:
            violations += 1
        if e_action_ok != e_action_checked:
            violations += 1
        total_equianharmonic_aut_action_ok += e_action_ok
        total_equianharmonic_aut_action_checked += e_action_checked

        prefix = f"p{p}"
        out[f"{prefix}_prime_p1mod3_ok"] = p_ok
        out[f"{prefix}_mod12"] = p_mod12
        out[f"{prefix}_mod4"] = p_mod4
        out[f"{prefix}_roots_ok"] = roots_ok
        out[f"{prefix}_i_root"] = i_root if i_root is not None else -1
        out[f"{prefix}_omega"] = omega
        out[f"{prefix}_equianharmonic_lambda"] = eq_lam
        out[f"{prefix}_harmonic_cases"] = h_cases
        out[f"{prefix}_harmonic_j1728_ok"] = h_j_ok
        out[f"{prefix}_harmonic_aut4_ok"] = h_aut4_ok
        out[f"{prefix}_harmonic_rational_aut_ok"] = h_rational_aut_ok
        out[f"{prefix}_harmonic_aut_action_ok"] = h_action_ok
        out[f"{prefix}_harmonic_aut_action_checked"] = h_action_checked
        out[f"{prefix}_equianharmonic_cases"] = e_cases
        out[f"{prefix}_equianharmonic_j0_ok"] = e_j_ok
        out[f"{prefix}_equianharmonic_aut6_ok"] = e_aut6_ok
        out[f"{prefix}_equianharmonic_aut_action_ok"] = e_action_ok
        out[f"{prefix}_equianharmonic_aut_action_checked"] = e_action_checked

        if not (
            p_ok
            and roots_ok
            and h_cases == 3
            and h_j_ok == 3
            and h_aut4_ok == 3
            and h_rational_aut_ok == 3
            and h_action_ok == h_action_checked
            and e_j_ok == 1
            and e_aut6_ok == 1
            and e_action_ok == e_action_checked
        ):
            violations += 1

    elapsed = time.perf_counter() - t0
    out["total_harmonic_cases"] = total_harmonic_cases
    out["total_harmonic_j1728_ok"] = total_harmonic_j1728_ok
    out["total_harmonic_aut4_ok"] = total_harmonic_aut4_ok
    out["total_harmonic_aut_action_ok"] = total_harmonic_aut_action_ok
    out["total_harmonic_aut_action_checked"] = total_harmonic_aut_action_checked
    out["total_equianharmonic_cases"] = total_equianharmonic_cases
    out["total_equianharmonic_j0_ok"] = total_equianharmonic_j0_ok
    out["total_equianharmonic_aut6_ok"] = total_equianharmonic_aut6_ok
    out["total_equianharmonic_aut_action_ok"] = total_equianharmonic_aut_action_ok
    out["total_equianharmonic_aut_action_checked"] = total_equianharmonic_aut_action_checked
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_harmonic_cases == 9
        and total_harmonic_j1728_ok == 9
        and total_harmonic_aut4_ok == 9
        and total_harmonic_aut_action_ok == total_harmonic_aut_action_checked
        and total_equianharmonic_cases == 3
        and total_equianharmonic_j0_ok == 3
        and total_equianharmonic_aut6_ok == 3
        and total_equianharmonic_aut_action_ok == total_equianharmonic_aut_action_checked
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8590 verification in {elapsed:.3f}s")
    print(
        f"harmonic={total_harmonic_j1728_ok}/{total_harmonic_cases} "
        f"(geo-aut4={total_harmonic_aut4_ok}, action={total_harmonic_aut_action_ok}/{total_harmonic_aut_action_checked}); "
        f"equianharmonic={total_equianharmonic_j0_ok}/{total_equianharmonic_cases} "
        f"(aut6={total_equianharmonic_aut6_ok}, action={total_equianharmonic_aut_action_ok}/{total_equianharmonic_aut_action_checked}); "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
