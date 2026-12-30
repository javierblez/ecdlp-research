#!/usr/bin/env python3
"""T-10192: lift-choice invariance obstruction for r-multiple p-adic formal
logarithms on non-anomalous prime-order E/F_p.

For 5 explicit curves E: y^2 = x^3 + a x + b over F_p (100 <= p <= 1000)
with prime order r != p, enumerate ALL p lifts of a generator P to
E~(Z/p^2 Z) (same a, b), compute [r]P~ in Jacobian coordinates over the
ring Z/p^2 Z (polynomial formulas, no inversions), and evaluate

    psi([r]P~) = t/p mod p,   t = -x/y = -X Z / Y  (Jacobian),

the standard isomorphism E_1(Z/p^2 Z) -> F_p.  Check that psi([r]P~)
hits every residue of F_p exactly once as the lift varies, that psi is
affine in the lift parameter u (x~ = x0 + p u) with nonzero slope, and
that for Q = [7]P the ratio psi([r]Q~)/psi([r]P~) (with a fixed lift of
P having psi = 1) also attains every value in F_p.

Pure Python stdlib, deterministic, no randomness.
"""
import json
import time
from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1 if i == 2 else 2
    return True


def count_points(p, a, b):
    """#E(F_p) via Legendre symbol sum."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def find_curves(want=5):
    """Deterministic search: primes p in [100,1000], small a,b, prime
    order r != p, nonsingular.  Spread p across the range by taking the
    first hit in each of `want` consecutive prime blocks."""
    starts = [100, 300, 500, 700, 900][:want]
    curves = []
    for start in starts:
        found = None
        for p in range(start, 1001):
            if not is_prime(p):
                continue
            for a in range(0, 8):
                for b in range(1, 12):
                    if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                        continue
                    r = count_points(p, a, b)
                    if r != p and is_prime(r):
                        found = (p, a, b, r)
                        break
                if found:
                    break
            if found:
                break
        assert found is not None
        curves.append(found)
    return curves


def find_point(p, a, b):
    """First affine point with y != 0 (a generator: order is prime)."""
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        for y in range(1, p):
            if (y * y) % p == rhs:
                return x, y
    raise AssertionError("no affine point")


# --- Jacobian arithmetic over Z/mZ (m = p^2), polynomial formulas only ---
def jac_double(Pt, a, m):
    X, Y, Z = Pt
    if Z % m == 0 or Y % m == 0:
        return (1, 1, 0)
    XX = X * X % m
    YY = Y * Y % m
    YYYY = YY * YY % m
    ZZ = Z * Z % m
    S = 2 * ((X + YY) ** 2 - XX - YYYY) % m          # 4 X Y^2
    M = (3 * XX + a * ZZ * ZZ) % m
    T = (M * M - 2 * S) % m
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % m
    Z3 = ((Y + Z) ** 2 - YY - ZZ) % m                # 2 Y Z
    return (X3, Y3, Z3)


def jac_add(Pt, Qt, a, m):
    X1, Y1, Z1 = Pt
    X2, Y2, Z2 = Qt
    if Z1 % m == 0:
        return Qt
    if Z2 % m == 0:
        return Pt
    Z1Z1 = Z1 * Z1 % m
    Z2Z2 = Z2 * Z2 % m
    U1 = X1 * Z2Z2 % m
    U2 = X2 * Z1Z1 % m
    S1 = Y1 * Z2 % m * Z2Z2 % m
    S2 = Y2 * Z1 % m * Z1Z1 % m
    H = (U2 - U1) % m
    I = (2 * H) ** 2 % m
    J = H * I % m
    rr = 2 * (S2 - S1) % m
    V = U1 * I % m
    if H == 0:
        if rr == 0:
            return jac_double(Pt, a, m)
        return (1, 1, 0)  # opposite points
    X3 = (rr * rr - J - 2 * V) % m
    Y3 = (rr * (V - X3) - 2 * S1 * J) % m
    Z3 = ((Z1 + Z2) ** 2 - Z1Z1 - Z2Z2) % m * H % m
    return (X3, Y3, Z3)


def jac_mul(k, Pt, a, m):
    R = (1, 1, 0)
    Q = Pt
    while k:
        if k & 1:
            R = jac_add(R, Q, a, m)
        Q = jac_double(Q, a, m)
        k >>= 1
    return R


def lifts_of(p, a, b, x0, y0):
    """All p lifts (x0 + p u, y0 + p v) mod p^2, Hensel in y (y0 != 0)."""
    m = p * p
    inv2y0 = pow(2 * y0 % p, -1, p)
    # constant defect of the chosen representatives, divisible by p
    c0 = ((y0 * y0 - (x0 ** 3 + a * x0 + b)) // p) % p
    out = []
    for u in range(p):
        # c0 + 2 y0 v - u (3 x0^2 + a) = 0 (mod p)
        v = ((u * (3 * x0 * x0 + a) - c0) % p) * inv2y0 % p
        xt, yt = x0 + p * u, y0 + p * v
        assert (yt * yt - (xt ** 3 + a * xt + b)) % m == 0
        out.append((xt, yt))
    return out


def psi_of_r_multiple(p, a, r, xt, yt):
    """psi([r](xt,yt)) in F_p; t = -X Z/Y, Z = p z1, psi = -X z1 / Y."""
    m = p * p
    X, Y, Z = jac_mul(r, (xt % m, yt % m, 1), a, m)
    assert Z % p == 0, "[r]P~ must reduce to O mod p"
    assert Y % p != 0, "Y must be a unit for a point of E_1 in this rep"
    # Z as an element of Z/p^2 with Z % p == 0 is Z = p*z1, z1 in [0,p)
    z1 = (Z % m) // p
    return (-(X % p) * z1 % p) * pow(Y % p, -1, p) % p


def add_mod_p(Pt, Qt, p, a):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if Pt == Qt:
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main():
    t0 = time.time()
    rows = []
    for (p, a, b, r) in find_curves(5):
        x0, y0 = find_point(p, a, b)
        assert (y0 * y0 - (x0 ** 3 + a * x0 + b)) % p == 0
        # generator check: [r]P = O mod p, P != O, r prime => order r
        acc = None
        for _ in range(r):
            acc = add_mod_p(acc, (x0, y0), p, a)
        assert acc is None

        psis = [psi_of_r_multiple(p, a, r, xt, yt)
                for (xt, yt) in lifts_of(p, a, b, x0, y0)]
        assert sorted(psis) == list(range(p)), (p, "psi not a bijection")
        slope = (psis[1] - psis[0]) % p
        assert slope != 0
        assert all(psis[u] == (psis[0] + u * slope) % p for u in range(p))

        # Independent cross-check 1: Jacobian [k]P~ vs affine arithmetic
        # mod p^2 for 1 <= k < r (all denominators are units mod p there).
        m = p * p
        xt0, yt0 = lifts_of(p, a, b, x0, y0)[0]
        aff = None
        for k in range(1, r):
            if aff is None:
                aff = (xt0, yt0)
            elif aff == (xt0, yt0):
                lam = (3 * aff[0] ** 2 + a) * pow(2 * aff[1] % m, -1, m) % m
                x3 = (lam * lam - 2 * aff[0]) % m
                aff = (x3, (lam * (aff[0] - x3) - aff[1]) % m)
            else:
                lam = (yt0 - aff[1]) * pow((xt0 - aff[0]) % m, -1, m) % m
                x3 = (lam * lam - aff[0] - xt0) % m
                aff = (x3, (lam * (aff[0] - x3) - aff[1]) % m)
            X, Y, Z = jac_mul(k, (xt0, yt0, 1), a, m)
            assert Z % p != 0
            assert X * pow(Z * Z % m, -1, m) % m == aff[0]
            assert Y * pow(Z ** 3 % m, -1, m) % m == aff[1]

        # Independent cross-check 2: the shift formula.  T_s in E_1 with
        # psi(T_s) = s has formal parameter t = p s and
        # w = t^3 + a t w^2 + b w^3 = p^3 s^3 + a p^7 s^7 + b p^9 s^9
        # (mod p^11), affine coordinates x = t/w, y = -1/w over Q.
        # Add T_s to P~ by the chord formula over Q (Fractions), reduce
        # mod p^2, and verify psi([r](P~ + T_s)) = psi([r]P~) + r s.
        base = psis[0]
        for s in range(p):
            if s == 0:
                ax, ay = xt0, yt0
            else:
                t = p * s
                w = Fraction(p ** 3 * s ** 3 + a * p ** 7 * s ** 7
                             + b * p ** 9 * s ** 9)
                xT, yT = Fraction(t) / w, Fraction(-1) / w
                lam = (yT - yt0) / (xT - xt0)
                x3 = lam * lam - xt0 - xT
                y3 = lam * (xt0 - x3) - yt0
                ax = (x3.numerator % m) * pow(x3.denominator % m, -1, m) % m
                ay = (y3.numerator % m) * pow(y3.denominator % m, -1, m) % m
            assert (ay * ay - (ax ** 3 + a * ax + b)) % m == 0
            assert ax % p == x0 and ay % p == y0  # still a lift of P
            assert psi_of_r_multiple(p, a, r, ax, ay) == (base + r * s) % p

        # Q = [7]P: ratio psi([r]Q~)/psi([r]P~) with psi([r]P~) fixed = 1
        Q = None
        for _ in range(7):
            Q = add_mod_p(Q, (x0, y0), p, a)
        assert Q is not None and Q[1] != 0
        qpsis = [psi_of_r_multiple(p, a, r, xt, yt)
                 for (xt, yt) in lifts_of(p, a, b, Q[0], Q[1])]
        assert sorted(qpsis) == list(range(p))
        ratios = sorted(qpsis)  # denominator fixed to 1
        assert ratios == list(range(p))

        rows.append({
            "p": p, "a": a, "b": b, "r": r, "P": [x0, y0], "Q7": list(Q),
            "lifts_tested": p, "psi_distinct": len(set(psis)),
            "psi0": psis[0], "psi_slope_in_u": slope,
            "q_psi_distinct": len(set(qpsis)),
            "ratio_distinct": len(set(ratios)),
        })
        print("p=%d a=%d b=%d r=%d P=%s lifts=%d psi_distinct=%d "
              "slope=%d ratio_distinct=%d"
              % (p, a, b, r, (x0, y0), p, len(set(psis)), slope,
                 len(set(ratios))))
    result = {
        "ok": True,
        "task": "T-10192",
        "curves": len(rows),
        "total_lifts_tested": sum(row["lifts_tested"] for row in rows),
        "all_psi_bijections": all(
            row["psi_distinct"] == row["p"] for row in rows),
        "all_ratios_cover_Fp": all(
            row["ratio_distinct"] == row["p"] for row in rows),
        "rows": rows,
    }
    print("elapsed_s=%.2f" % (time.time() - t0))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
