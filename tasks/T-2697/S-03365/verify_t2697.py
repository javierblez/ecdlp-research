#!/usr/bin/env python3
"""
Standalone verifier for T-2697:
  Reduced binary quadratic forms, Gauss bound 3*a^2 <= |D|,
  exact class-number-1 enumeration for -200 <= D < 0 (all 9 Heegner discriminants),
  j(D) = c_D^3 and |1728 - j(D)| = |D| * s_D^2 identities,
  and live CM elliptic curves E / F_p with H_D(j(E)) == 0 (mod p)
  and Frobenius trace certified by 4p = t^2 - D * v^2.
"""

import json
import math
import time

HEEGNER = [
    (-3, 0, 0, 24),
    (-4, 1728, 12, 0),
    (-7, -3375, -15, 27),
    (-8, 8000, 20, 28),
    (-11, -32768, -32, 56),
    (-19, -884736, -96, 216),
    (-43, -884736000, -960, 4536),
    (-67, -147197952000, -5280, 46872),
    (-163, -262537412640768000, -640320, 40133016),
]


def is_squarefree(n: int) -> bool:
    n = abs(n)
    if n == 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def is_fundamental_neg_disc(D: int) -> bool:
    if D >= 0:
        return False
    r = D % 4
    if r == 1:
        return is_squarefree(D)
    if r == 0:
        m = D // 4
        return (m % 4 in (2, 3)) and is_squarefree(m)
    return False


def enumerate_reduced_primitive_forms(D: int):
    """Return all reduced primitive positive-definite forms (a, b, c) of discriminant D < 0."""
    assert D < 0 and (D % 4 in (0, 1))
    absD = -D
    a_max = math.isqrt(absD // 3)
    forms = []
    for a in range(1, a_max + 1):
        for b in range(-a, a + 1):
            if (b * b - D) % (4 * a) != 0:
                continue
            c = (b * b - D) // (4 * a)
            if c < a:
                continue
            # Tie-breaking boundary: if |b| == a or a == c then b >= 0
            if (abs(b) == a or a == c) and b < 0:
                continue
            if math.gcd(math.gcd(a, abs(b)), c) != 1:
                continue
            assert b * b - 4 * a * c == D
            assert 3 * a * a <= absD
            forms.append((a, b, c))
    return forms


def act_S(a: int, b: int, c: int):
    return (c, -b, a)


def act_Tk(a: int, b: int, c: int, k: int):
    return (a, b + 2 * a * k, a * k * k + b * k + c)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def legendre(a: int, p: int) -> int:
    return pow(a % p, (p - 1) // 2, p)


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, A: int, p: int):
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
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, A: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, A, p)
        Q = ec_add(Q, Q, A, p)
        k >>= 1
    return R


def sample_points(A: int, B: int, p: int, count: int = 10):
    pts = []
    x = 1
    while len(pts) < count:
        rhs = (pow(x, 3, p) + A * x + B) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            pts.append((x, y))
        x += 1
    return pts


def find_cm_prime(D: int, min_p: int = 10_000_000):
    """Find a certified prime p > min_p with 4p = t^2 - D * v^2 and p > 3."""
    absD = -D
    if D % 4 == 0:
        # 4p = (2u)^2 + absD * 1^2 => p = u^2 + (absD // 4)
        d0 = absD // 4
        u = math.isqrt(min_p) + 1
        while True:
            p = u * u + d0
            if p > min_p and is_prime(p):
                t = 2 * u
                assert 4 * p == t * t - D * 1
                return p, t, 1
            u += 1
    elif D % 8 == 1:
        # For D = 1 (mod 8) (e.g. D = -7), (t^2 - D)/4 is always even for odd v; use v = 2, t = 2u => p = u^2 - D.
        u = (math.isqrt(min_p) + 1) & ~1
        while True:
            p = u * u + absD
            if p > min_p and is_prime(p):
                t = 2 * u
                assert 4 * p == t * t - D * 4
                return p, t, 2
            u += 2
    else:
        # D = 5 (mod 8): 4p = t^2 + absD * 1^2 with t odd gives odd p
        t = math.isqrt(4 * min_p) | 1
        while True:
            num = t * t + absD
            if num % 4 == 0:
                p = num // 4
                if p > min_p and is_prime(p):
                    assert 4 * p == t * t - D * 1
                    return p, t, 1
            t += 2


def verify_cm_curve(D: int, j_val: int):
    p, t, v = find_cm_prime(D)
    j_mod = j_val % p
    if j_val == 0:
        # y^2 = x^3 + B; test small B to hit trace +/- t
        for B in range(1, 30):
            A = 0
            pts = sample_points(A, B, p, 8)
            for sign in (-1, 1):
                N = p + 1 + sign * t
                if all(ec_mul(N, P, A, p) is None for P in pts):
                    # Verify the opposite trace does NOT annihilate all points
                    N_opp = p + 1 - sign * t
                    assert any(ec_mul(N_opp, P, A, p) is not None for P in pts)
                    disc_mod = (4 * pow(A, 3, p) + 27 * pow(B, 2, p)) % p
                    assert disc_mod != 0
                    j_E = (1728 * 4 * pow(A, 3, p) * pow(disc_mod, -1, p)) % p
                    assert (j_E - j_val) % p == 0
                    return {"D": D, "p": p, "t": -sign * t, "v": v, "A": A, "B": B, "j_mod_p": j_E, "H_D_mod_p": (j_E - j_val) % p, "order": N}
        raise RuntimeError(f"No twist matched for D={D}")
    elif j_val == 1728:
        for A in range(1, 30):
            B = 0
            pts = sample_points(A, B, p, 8)
            for sign in (-1, 1):
                N = p + 1 + sign * t
                if all(ec_mul(N, P, A, p) is None for P in pts):
                    N_opp = p + 1 - sign * t
                    assert any(ec_mul(N_opp, P, A, p) is not None for P in pts)
                    disc_mod = (4 * pow(A, 3, p) + 27 * pow(B, 2, p)) % p
                    assert disc_mod != 0
                    j_E = (1728 * 4 * pow(A, 3, p) * pow(disc_mod, -1, p)) % p
                    assert (j_E - j_val) % p == 0
                    return {"D": D, "p": p, "t": -sign * t, "v": v, "A": A, "B": B, "j_mod_p": j_E, "H_D_mod_p": (j_E - j_val) % p, "order": N}
        raise RuntimeError(f"No twist matched for D={D}")
    else:
        denom = (1728 - j_mod) % p
        assert denom != 0
        k = (j_mod * pow(denom, -1, p)) % p
        A = (3 * k) % p
        B = (2 * k) % p
        disc_mod = (4 * pow(A, 3, p) + 27 * pow(B, 2, p)) % p
        assert disc_mod != 0
        j_E = (1728 * 4 * pow(A, 3, p) * pow(disc_mod, -1, p)) % p
        assert (j_E - j_val) % p == 0
        pts = sample_points(A, B, p, 8)
        for sign in (-1, 1):
            N = p + 1 + sign * t
            if all(ec_mul(N, P, A, p) is None for P in pts):
                N_opp = p + 1 - sign * t
                assert any(ec_mul(N_opp, P, A, p) is not None for P in pts)
                return {"D": D, "p": p, "t": -sign * t, "v": v, "A": A, "B": B, "j_mod_p": j_E, "H_D_mod_p": (j_E - j_val) % p, "order": N}
        raise RuntimeError(f"Neither quadratic twist matched for D={D}")


def main():
    t0 = time.perf_counter()

    # 1. Enumerate all reduced primitive forms for -200 <= D < 0, D = 0, 1 (mod 4)
    total_discs = 0
    total_fund_discs = 0
    total_reduced_forms = 0
    sl2_checks = 0
    gauss_bound_all_hold = True
    fund_h1_discs = []
    nonfund_h1_discs = []
    max_h = 0
    max_h_disc = None

    for D in range(-200, 0):
        if D % 4 not in (0, 1):
            continue
        total_discs += 1
        forms = enumerate_reduced_primitive_forms(D)
        h = len(forms)
        total_reduced_forms += h
        if h > max_h:
            max_h = h
            max_h_disc = D
        for (a, b, c) in forms:
            if 3 * a * a > -D:
                gauss_bound_all_hold = False
            # Verify SL_2(Z) S and T^k discriminant & primitivity invariance
            sa, sb, sc = act_S(a, b, c)
            assert sb * sb - 4 * sa * sc == D
            assert math.gcd(math.gcd(abs(sa), abs(sb)), abs(sc)) == 1
            sl2_checks += 1
            for k in (-2, -1, 1, 2):
                ta, tb, tc = act_Tk(a, b, c, k)
                assert tb * tb - 4 * ta * tc == D
                assert math.gcd(math.gcd(abs(ta), abs(tb)), abs(tc)) == 1
                sl2_checks += 1

        if is_fundamental_neg_disc(D):
            total_fund_discs += 1
            if h == 1:
                fund_h1_discs.append(D)
        else:
            if h == 1:
                nonfund_h1_discs.append(D)

    expected_heegner = sorted([d for (d, _, _, _) in HEEGNER])
    assert fund_h1_discs == expected_heegner, f"Expected {expected_heegner}, got {fund_h1_discs}"

    # 2. Verify all 9 Heegner j(D) = c_D^3 and |1728 - j(D)| = |D| * s_D^2 identities
    identities_ok = True
    for (D, j_val, c_val, s_val) in HEEGNER:
        assert j_val == c_val ** 3
        assert abs(1728 - j_val) == abs(D) * (s_val ** 2)
        if D == -8:
            assert 1728 - j_val == -8 * (28 ** 2)
        elif D <= -7 and D % 2 != 0:
            assert 1728 - j_val == (-D) * (s_val ** 2)
        elif D == -3:
            assert j_val == 0
        elif D == -4:
            assert j_val == 1728

    # 3. Verify H_D(j(E)) == 0 (mod p) and CM order on live curves for all 9 Heegner D
    cm_curves = []
    for (D, j_val, _, _) in HEEGNER:
        cm_curves.append(verify_cm_curve(D, j_val))

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "ok": True,
        "elapsed_s": elapsed,
        "disc_range_min": -200,
        "disc_range_max": -3,
        "total_valid_discriminants": total_discs,
        "total_fundamental_discriminants": total_fund_discs,
        "total_reduced_primitive_forms": total_reduced_forms,
        "sl2_invariance_checks": sl2_checks,
        "gauss_bound_3a2_le_absD_all_pass": gauss_bound_all_hold,
        "max_class_number_in_range": max_h,
        "max_class_number_disc": max_h_disc,
        "fundamental_h1_count": len(fund_h1_discs),
        "fundamental_h1_discs": fund_h1_discs,
        "nonfundamental_h1_discs": nonfund_h1_discs,
        "heegner_identities_all_pass": identities_ok,
        "cm_curves_verified": len(cm_curves),
        "cm_all_H_D_zero_mod_p": all(c["H_D_mod_p"] == 0 for c in cm_curves),
        "cm_certificates": cm_curves,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
