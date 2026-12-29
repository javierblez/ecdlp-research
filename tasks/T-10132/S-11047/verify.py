#!/usr/bin/env python3
"""Independent numeric verification of the T-10132 claims.

Checks performed (all over prime fields F_p, p in {7,13,31,97}):

1. Rational 2-torsion of E_b: y^2 = x^3 + b (char != 2,3, b != 0):
   the 2-torsion points are exactly O together with the points (x,0)
   for which x^3 = -b.  Hence a rational 2-torsion point exists iff
   -b is a cube in F_p.

2. The task's claimed Velu codomain (a j=0 curve, i.e. b' = -3b) is
   false.  The true Velu coefficients for kernel <(e,0)> with
   e^3 = -b are a' = -15 e^2 and b' = 22 b, giving
   j(E') = 54000 != 0.  We verify the j-invariant of the true
   codomain (a'=-15 e^2, b'=22 b) equals 54000 mod p, that a' != 0,
   and that b' = 22 b != -3 b.

3. Twist relation: the map (x,y) -> (9x, 27y) sends every point of
   E_b to a point of E_{3^6 b} = E_{729 b}.

All output is a single JSON object on the last stdout line.
"""
import json

PRIMES = [7, 13, 31, 97]
BS = [1, 2, 5, 10]


def is_qr(a, p):
    a %= p
    if a == 0:
        return True
    return pow(a, (p - 1) // 2, p) == 1


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    for y in range(p):
        if (y * y - a) % p == 0:
            return y
    return None


def curve_points(p, b, a=0):
    """All F_p-rational points of y^2 = x^3 + a*x + b, as (x,y) with
    None meaning the point at infinity O."""
    pts = [(None, None)]
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif is_qr(rhs, p):
            y = sqrt_mod(rhs, p)
            if y is not None:
                pts.append((x, y))
                pts.append((x, p - y))
    return pts


def j_inv(p, a, b):
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    num = (1728 * 4 * pow(a, 3, p)) % p
    if den == 0:
        return None
    return (num * pow(den, p - 2, p)) % p


def check_2torsion():
    """2-torsion criterion for E_b over each (p,b)."""
    res = {}
    for p in PRIMES:
        cubes = set(pow(x, 3, p) for x in range(p))
        for b in BS:
            if b % p == 0:
                continue
            negb = (-b) % p
            exists_cube = negb in cubes
            t2_pts = sorted(x for x in range(p) if (pow(x, 3, p) + b) % p == 0)
            pts = curve_points(p, b)
            actual = sorted(x for (x, y) in pts if y == 0 and x is not None)
            ok_criterion = (t2_pts == actual)
            ok_exists = exists_cube == (len(t2_pts) > 0)
            ok_conv = all((pow(x, 3, p) + b) % p == 0 for x in t2_pts)
            res["%d,%d" % (p, b)] = {
                "ok": ok_criterion and ok_exists and ok_conv,
                "t2_points": t2_pts,
                "cube_exists": exists_cube,
            }
    return res


def check_velu_codomain():
    """Verify the true Velu coefficients a'=-15e^2, b'=22b (j'=54000)
    and that the task's claimed j=0 codomain (b'=-3b) is impossible."""
    res = {}
    for p in PRIMES:
        cubes = {}
        for x in range(1, p):
            cubes.setdefault(pow(x, 3, p), []).append(x)
        for b in BS:
            if b % p == 0:
                continue
            negb = (-b) % p
            if negb not in cubes:
                continue
            e = cubes[negb][0]
            a_true = (-15 * pow(e, 2, p)) % p
            b_true = (22 * b) % p
            j_true = j_inv(p, a_true, b_true)
            ok_j = (j_true is not None and j_true == 54000 % p)
            ok_a = (a_true != 0)
            ok_b = (b_true != (-3 * b) % p)
            j_claim = j_inv(p, 0, (-3 * b) % p)
            res["%d,%d" % (p, b)] = {
                "e": e,
                "a_true": a_true,
                "b_true": b_true,
                "j_true_mod_p": j_true,
                "ok_j_is_54000": ok_j,
                "a_true_nonzero": ok_a,
                "b_true_not_minus_3b": ok_b,
                "j_claimed_codomain": j_claim,
            }
    return res


def check_twist():
    """(x,y) -> (9x, 27y) maps E_b onto E_{729 b}."""
    res = {}
    for p in PRIMES:
        for b in BS[:2]:
            pts = curve_points(p, b)
            ok = True
            for (x, y) in pts:
                if x is None:
                    continue
                X = (9 * x) % p
                Y = (27 * y) % p
                rhs = (pow(X, 3, p) + 729 * b) % p
                if (Y * Y) % p != rhs:
                    ok = False
            res["%d,%d" % (p, b)] = {"points_map_into_E_729b": ok}
    return res


def main():
    out = {}
    out["2torsion"] = check_2torsion()
    out["velu_codomain"] = check_velu_codomain()
    out["twist"] = check_twist()
    ok = True
    for section in ("2torsion", "velu_codomain", "twist"):
        for key, val in out[section].items():
            if not val.get("ok", True):
                ok = False
            if "ok_j_is_54000" in val and not val["ok_j_is_54000"]:
                ok = False
            if "a_true_nonzero" in val and not val["a_true_nonzero"]:
                ok = False
            if "b_true_not_minus_3b" in val and not val["b_true_not_minus_3b"]:
                ok = False
            if "points_map_into_E_729b" in val and not val["points_map_into_E_729b"]:
                ok = False
    out["ok"] = ok
    print(json.dumps(out))


if __name__ == "__main__":
    main()
