#!/usr/bin/env python3
"""Deterministic certificate for T-10046.

Curve E: y^2 = x^3 + 11 over F_1009, prime order 967.
Checks the point count, the fiber table used in Main.lean, the
generator P=(1,711), the order-3 endomorphism phi(x,y)=(374*x,y),
and the scalar relation phi(P) = [824]P together with
824^2 + 824 + 1 == 0 (mod 967), 824 != 1.
"""
import json

P_MOD = 1009
B = 11
ORDER = 967
BETA = 374
M = 824
GEN = (1, 711)


def inv(a):
    return pow(a % P_MOD, -1, P_MOD)


def add(pt, qt):
    if pt is None:
        return qt
    if qt is None:
        return pt
    x1, y1 = pt
    x2, y2 = qt
    if x1 == x2 and (y1 + y2) % P_MOD == 0:
        return None
    if pt == qt:
        lam = (3 * x1 * x1) * inv(2 * y1) % P_MOD
    else:
        lam = (y2 - y1) * inv(x2 - x1) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def mul(pt, n):
    out = None
    while n > 0:
        if n & 1:
            out = add(out, pt)
        pt = add(pt, pt)
        n >>= 1
    return out


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    violations = []

    if not is_prime(P_MOD):
        violations.append("p not prime")
    if not is_prime(ORDER):
        violations.append("967 not prime")

    # Discriminant nonzero: y^2 = x^3 + b has Delta = -432*b^2.
    disc = (-432 * B * B) % P_MOD
    if disc == 0:
        violations.append("singular curve")

    # Enumerate all affine points by x-fibers.
    x_table = []
    good_x = 0
    bad_x = 0
    total_affine = 0
    y_zero_roots = 0
    for x in range(P_MOD):
        c = (x * x * x + B) % P_MOD
        ys = [y for y in range(P_MOD) if (y * y) % P_MOD == c]
        if c == 0:
            y_zero_roots += 1
        if len(ys) == 2:
            good_x += 1
            # choose the same canonical smaller square root as in the table
            y0 = min(ys)
            if y0 == 0 or (y0 * y0) % P_MOD != c:
                violations.append(f"bad witness at x={x}")
            x_table.append(1)
            total_affine += 2
        elif len(ys) == 0:
            bad_x += 1
            if pow(c, 504, P_MOD) != P_MOD - 1:
                violations.append(f"Euler criterion failed at x={x}")
            x_table.append(0)
        else:
            violations.append(f"unexpected fiber size {len(ys)} at x={x}")

    if total_affine + 1 != ORDER:
        violations.append("point count mismatch")
    if good_x != 483 or bad_x != 526 or y_zero_roots != 0:
        violations.append("fiber census mismatch")
    if 2 * good_x != 966:
        violations.append("affine sum mismatch")

    # Group order and generator.
    if GEN[1] * GEN[1] % P_MOD != (GEN[0] ** 3 + B) % P_MOD:
        violations.append("P not on curve")
    if mul(GEN, ORDER) is not None:
        violations.append("[967]P != O")
    if GEN == (0, 0):
        violations.append("P is zero")

    # Endomorphism and scalar action.
    if (BETA ** 3) % P_MOD != 1:
        violations.append("beta^3 != 1")
    phi_P = ((BETA * GEN[0]) % P_MOD, GEN[1])
    if phi_P != (374, 711):
        violations.append("phi(P) coordinate mismatch")
    if mul(GEN, M) != phi_P:
        violations.append("[824]P != phi(P)")
    if (M * M + M + 1) % ORDER != 0:
        violations.append("m^2+m+1 != 0 mod 967")
    if M % ORDER == 1:
        violations.append("m == 1")
    if (M ** 3) % ORDER != 1:
        violations.append("m^3 != 1 mod 967")

    # Build the full cyclic subgroup and verify phi acts as [824] everywhere.
    log_table = {}
    cur = None
    for n in range(ORDER):
        if cur is not None:
            log_table[cur] = n
        cur = add(cur, GEN)
    if cur is not None:
        violations.append("[967]P != O during log table build")
    affine_points = []
    for x in range(P_MOD):
        c = (x * x * x + B) % P_MOD
        for y in range(P_MOD):
            if (y * y) % P_MOD == c:
                affine_points.append((x, y))
    if len(affine_points) != 966:
        violations.append("affine enumeration count mismatch")
    if len(log_table) != 966:
        violations.append("subgroup enumeration count mismatch")
    phi_scalar_all = True
    for pt in affine_points:
        if pt not in log_table:
            phi_scalar_all = False
            break
        image = ((BETA * pt[0]) % P_MOD, pt[1])
        if image != mul(pt, M):
            phi_scalar_all = False
            break
    if not phi_scalar_all:
        violations.append("phi is not scalar 824 on all points")

    report = {
        "curve": {"p": P_MOD, "b": B, "order": ORDER, "discriminant": disc},
        "fiber_census": {
            "square_x": good_x,
            "nonsquare_x": bad_x,
            "zero_rhs_x": y_zero_roots,
            "affine_points": total_affine,
            "total_points_with_infinity": total_affine + 1,
        },
        "generator": {
            "P": list(GEN),
            "on_curve": True,
            "order_967": mul(GEN, ORDER) is None,
            "phi_P": list(phi_P),
            "[824]P": list(mul(GEN, M)),
        },
        "scalar": {
            "beta": BETA,
            "beta_cubed_mod_p": pow(BETA, 3, P_MOD),
            "m": M,
            "m_sq_plus_m_plus_1_mod_r": (M * M + M + 1) % ORDER,
            "m_ne_1": M % ORDER != 1,
            "phi_is_scalar_on_all_966_points": phi_scalar_all,
            "table_checksum": sum(x_table),
        },
        "violations": len(violations),
        "details": violations,
    }
    print("VERIFY_DETAILS: " + json.dumps(report, sort_keys=True))
    if violations:
        print("ECDLP_RESULT_JSON: " + json.dumps({"ok": False}))
        raise SystemExit(1)
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
