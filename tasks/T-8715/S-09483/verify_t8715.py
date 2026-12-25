#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8715:
Weil pairing e_m on full rational m-torsion E[m](F_p) ~= (Z/m)^2 for
m in {3, 5, 7}, on three explicit elliptic curves.

Curves (all parameters and E[m] basis points inline):
  m=3: E/F_1009: y^2 = x^3 + 2,       #E=1053=3^4*13, P1=(0,439),  P2=(261,886)
  m=5: E/F_1021: y^2 = x^3 + 5,       #E=975=5^2*39,  P1=(54,359), P2=(158,919)
  m=7: E/F_1009: y^2 = x^3 + 4,       #E=1029=7^2*21, P1=(25,245), P2=(36,668)

Miller line/vertical functions with an auxiliary offset point S compute
the Weil pairing via
  e_m(P,Q) = [f_{m,P}(Q+S)/f_{m,P}(S)] * [f_{m,Q}(-S)/f_{m,Q}(P-S)]
(no extra sign with this line convention).  Identity pairings equal 1.

For each m, all m^2 points a*P1 + b*P2 are generated and all m^4 ordered
pairs (P,Q) are checked for:
  (a) e_m(P,Q)^m = 1;
  (b) e_m(P,P) = 1 and e_m(Q,P) = e_m(P,Q)^(-1);
  (c) bilinearity (exact determinant formula e_m(P,Q)=g^(a*d-b*c));
  (d) non-degeneracy g=e_m(P1,P2) != 1 (and exact order m);
  (e) independence of the offset point S (up to 3 valid S values, all
      pairs identical), plus direct additivity spot checks on basis sums.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

CURVES = (
    {
        "name": "m3",
        "m": 3, "p": 1009, "a": 0, "b": 2, "order": 1053,
        "P1": (0, 439), "P2": (261, 886),
    },
    {
        "name": "m5",
        "m": 5, "p": 1021, "a": 0, "b": 5, "order": 975,
        "P1": (54, 359), "P2": (158, 919),
    },
    {
        "name": "m7",
        "m": 7, "p": 1009, "a": 0, "b": 4, "order": 1029,
        "P1": (25, 245), "P2": (36, 668),
    },
)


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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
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
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def make_ops(p, a):
    def add(P, Q):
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

    return add


def neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def mul(k, P, p, add):
    if k < 0:
        return mul(-k, neg(P, p), p, add)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = add(R, Q)
        Q = add(Q, Q)
        n >>= 1
    return R


def point_count(p, a, b):
    total = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def curve_points(p, a, b, limit=120):
    pts = []
    for x in range(1, p):
        y = sqrt_mod((x * x % p * x + a * x + b) % p, p)
        if y is not None:
            pts.append((x, y))
            pts.append((x, (p - y) % p))
        if len(pts) >= limit:
            break
    return pts


def make_weil(m, p, a, add):
    def line_val(lam, T, R):
        return (R[1] - T[1] - lam * (R[0] - T[0])) % p

    def vert_val(T2, R):
        return 1 if T2 is None else (R[0] - T2[0]) % p

    def miller_f(P, R):
        if P is None or R is None:
            return None
        T = P
        f = 1
        bits = bin(m)[3:]
        for bit in bits:
            if T is None or T[1] == 0:
                return None
            lam = (3 * T[0] * T[0] + a) * pow((2 * T[1]) % p, -1, p) % p
            T2 = add(T, T)
            num = line_val(lam, T, R)
            den = vert_val(T2, R)
            if den == 0:
                return None
            f = f * f % p * num % p * pow(den, -1, p) % p
            T = T2
            if bit == "1":
                if T is None:
                    return None
                if T[0] == P[0] and (T[1] + P[1]) % p == 0:
                    num = (R[0] - P[0]) % p
                    Tnew = None
                    den = 1
                elif T == P:
                    lam = (3 * T[0] * T[0] + a) * pow((2 * T[1]) % p, -1, p) % p
                    Tnew = add(T, P)
                    num = line_val(lam, T, R)
                    den = vert_val(Tnew, R)
                else:
                    lam = (P[1] - T[1]) * pow((P[0] - T[0]) % p, -1, p) % p
                    Tnew = add(T, P)
                    num = line_val(lam, T, R)
                    den = vert_val(Tnew, R)
                if den == 0:
                    return None
                f = f * num % p * pow(den, -1, p) % p
                T = Tnew
        if T is not None:
            return None
        return f % p

    def pairing(P, Q, S):
        if P is None or Q is None:
            return 1
        a1 = miller_f(P, add(Q, S))
        a2 = miller_f(P, S)
        if a1 is None or a2 is None or a2 == 0:
            return None
        b1 = miller_f(Q, neg(S, p))
        b2 = miller_f(Q, add(P, neg(S, p)))
        if b1 is None or b2 is None or b2 == 0:
            return None
        return a1 * pow(a2, -1, p) % p * b1 % p * pow(b2, -1, p) % p

    return pairing


def analyze_curve(spec, out):
    name = spec["name"]
    m = spec["m"]
    p = spec["p"]
    a = spec["a"]
    b = spec["b"]
    P1 = spec["P1"]
    P2 = spec["P2"]
    listed_order = spec["order"]
    add = make_ops(p, a)
    violations = 0

    p_ok = is_prime(p)
    nonsing = (4 * a ** 3 + 27 * b ** 2) % p != 0
    order_exact = point_count(p, a, b)
    order_ok = (order_exact == listed_order and order_exact % (m * m) == 0)
    on1 = (P1[1] * P1[1] - (P1[0] ** 3 + a * P1[0] + b)) % p == 0
    on2 = (P2[1] * P2[1] - (P2[0] ** 3 + a * P2[0] + b)) % p == 0
    p1_order = (mul(m, P1, p, add) is None
                and mul(m - 1, P1, p, add) == neg(P1, p))
    p2_order = (mul(m, P2, p, add) is None
                and mul(m - 1, P2, p, add) == neg(P2, p))
    if not (p_ok and nonsing and order_ok and on1 and on2
            and p1_order and p2_order):
        violations += 1

    def combo(i, j):
        return add(mul(i, P1, p, add), mul(j, P2, p, add))

    combos = [combo(i, j) for i in range(m) for j in range(m)]
    basis_ok = (len(set(combos)) == m * m)
    if not basis_ok:
        violations += 1
    # spot verify all m-torsion multiples lie in E[m]
    torsion_ok = all(mul(m, P, p, add) is None for P in combos)
    if not torsion_ok:
        violations += 1

    pairing = make_weil(m, p, a, add)
    # find up to 3 auxiliary offset points valid for all ordered pairs
    candidates = curve_points(p, a, b, 160)
    valid_S = []
    for S in candidates:
        ok = True
        for P in combos:
            for Q in combos:
                if pairing(P, Q, S) is None:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            valid_S.append(S)
            if len(valid_S) == 3:
                break
    if len(valid_S) < 3:
        violations += 1

    S0 = valid_S[0]
    pair_vals = [[pairing(P, Q, S0) for Q in combos] for P in combos]
    g = pairing(P1, P2, S0)
    nondeg = (g is not None and g != 1 and pow(g, m, p) == 1)
    if not nondeg:
        violations += 1

    pow_ok = 0
    alt_diag_ok = 0
    alt_sym_ok = 0
    bil_det_ok = 0
    for iP in range(m):
        for jP in range(m):
            idxP = iP * m + jP
            for iQ in range(m):
                for jQ in range(m):
                    idxQ = iQ * m + jQ
                    v = pair_vals[idxP][idxQ]
                    if pow(v, m, p) == 1:
                        pow_ok += 1
                    if idxP == idxQ and v == 1:
                        alt_diag_ok += 1
                    if (v * pair_vals[idxQ][idxP]) % p == 1:
                        alt_sym_ok += 1
                    det = (iP * jQ - jP * iQ) % m
                    if v == pow(g, det, p):
                        bil_det_ok += 1

    # Explicit bilinearity additivity on basis-sum relations for all Q / P.
    add_bil_ok = True
    Psum = add(P1, P2)
    Psum_idx = combos.index(Psum)
    P1_idx = combos.index(P1)
    P2_idx = combos.index(P2)
    for idxQ in range(m * m):
        lhs = pair_vals[Psum_idx][idxQ]
        rhs = pair_vals[P1_idx][idxQ] * pair_vals[P2_idx][idxQ] % p
        if lhs != rhs:
            add_bil_ok = False
    for idxP in range(m * m):
        lhs = pair_vals[idxP][Psum_idx]
        rhs = pair_vals[idxP][P1_idx] * pair_vals[idxP][P2_idx] % p
        if lhs != rhs:
            add_bil_ok = False
    if not add_bil_ok:
        violations += 1

    # Confirm pairing independence of S across all ordered pairs.
    sindep_ok = True
    for S in valid_S[1:]:
        for idxP, P in enumerate(combos):
            for idxQ, Q in enumerate(combos):
                if pairing(P, Q, S) != pair_vals[idxP][idxQ]:
                    sindep_ok = False
    if not sindep_ok:
        violations += 1

    total_pairs = m ** 4
    if (pow_ok != total_pairs or alt_diag_ok != m * m
            or alt_sym_ok != total_pairs or bil_det_ok != total_pairs):
        violations += 1

    out.update({
        f"{name}_m": m,
        f"{name}_p": p,
        f"{name}_a": a,
        f"{name}_b": b,
        f"{name}_curve_order": order_exact,
        f"{name}_p_prime_ok": p_ok,
        f"{name}_nonsingular_ok": nonsing,
        f"{name}_order_m2_divisible_ok": order_ok,
        f"{name}_P1_on_curve_ok": on1,
        f"{name}_P2_on_curve_ok": on2,
        f"{name}_P1_order_m_ok": p1_order,
        f"{name}_P2_order_m_ok": p2_order,
        f"{name}_basis_full_Em_ok": basis_ok,
        f"{name}_all_Em_torsion_ok": torsion_ok,
        f"{name}_S_tested": len(valid_S),
        f"{name}_S1_x": valid_S[0][0] if valid_S else -1,
        f"{name}_S1_y": valid_S[0][1] if valid_S else -1,
        f"{name}_g_P1P2": g if g is not None else -1,
        f"{name}_nondegenerate_order_m_ok": nondeg,
        f"{name}_total_ordered_pairs_checked": total_pairs,
        f"{name}_power_m_ok": pow_ok,
        f"{name}_alternating_diag_ok": alt_diag_ok,
        f"{name}_alternating_symmetry_ok": alt_sym_ok,
        f"{name}_bilinear_determinant_ok": bil_det_ok,
        f"{name}_bilinear_additivity_ok": add_bil_ok,
        f"{name}_offset_S_independence_ok": sindep_ok,
    })
    return violations, total_pairs, pow_ok, alt_sym_ok, bil_det_ok


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8715",
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_pairs = 0
    total_power = 0
    total_alt_sym = 0
    total_bil = 0
    for spec in CURVES:
        v, tp, pw, alts, bl = analyze_curve(spec, out)
        violations += v
        total_pairs += tp
        total_power += pw
        total_alt_sym += alts
        total_bil += bl
    out.update({
        "total_ordered_pairs_checked": total_pairs,
        "total_power_m_ok": total_power,
        "total_alternating_symmetry_ok": total_alt_sym,
        "total_bilinear_determinant_ok": total_bil,
        "violations": violations,
        "ok": (
            violations == 0
            and total_power == total_pairs
            and total_alt_sym == total_pairs
            and total_bil == total_pairs
            and total_pairs == 3 ** 4 + 5 ** 4 + 7 ** 4
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8715 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
