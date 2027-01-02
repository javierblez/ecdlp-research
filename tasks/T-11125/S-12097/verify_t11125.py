#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11125.

Checks, over several small finite fields K = F_p with p > 3:
  * the Velu 3-isogeny domain/codomain equations and discriminants;
  * phi maps affine E-points with x != 0 into E';
  * phi_dual maps affine E'-points with D(X) != 0 into E;
  * on all E-points satisfying the side conditions x != 0, y != 0,
    D(phi(P)) != 0, x([2]P) != x, the composed map phi_dual(phi(P))
    equals affine tripling [3]P computed by the elliptic-curve group law;
  * the abstract coprime-degree transfer theorem over cyclic finite
    additive groups Z/r with gcd(3,r)=1.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json

PARAMS = [
    (61, 1, 1),
    (73, 1, 2),
    (97, 1, 1),
    (101, 1, 2),
    (103, 2, 1),
]


def inv(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv(b, p) % p


def curveE(u, v, x, y, p):
    return (y * y - (x ** 3 + u * u * x * x + 2 * u * v * x + v * v)) % p == 0


def curveEp(u, v, X, Y, p):
    rhs = (X ** 3 + u * u * X * X - 18 * u * v * X - 27 * v * v -
           16 * (u ** 3) * v) % p
    return (Y * Y - rhs) % p == 0


def phiX(u, v, x, p):
    return (x + div(4 * u * v, x, p) + div(4 * v * v, x * x % p, p)) % p


def phiY(u, v, x, y, p):
    return (y * (1 - div(4 * u * v, x * x % p, p) -
                 div(8 * v * v, (x ** 3) % p, p))) % p


def Dfunc(u, X, p):
    # D = X + (4/3) u^2
    return (X + div(4 * u * u, 3, p)) % p


def tCoeff(u, v, p):
    return (div(16, 3, p) * pow(u, 4, p) - 36 * u * v) % p


def wCoeff(u, v, p):
    delta = (27 * v - 4 * pow(u, 3, p)) % p
    return (-div(4, 27, p) * delta * delta) % p


def phiDualX(u, v, X, p):
    D = Dfunc(u, X, p)
    t = tCoeff(u, v, p)
    w = wCoeff(u, v, p)
    val = (X + div(t, D, p) + div(w, D * D % p, p) -
           div(8 * u * u, 3, p)) % p
    return div(val, 9, p)


def phiDualY(u, v, X, Y, p):
    D = Dfunc(u, X, p)
    t = tCoeff(u, v, p)
    w = wCoeff(u, v, p)
    bracket = (1 - div(t, D * D % p, p) -
               div(2 * w, (D ** 3) % p, p)) % p
    return div(Y * bracket, 27, p)


def ec_add(P, Q, u, v, p):
    """Affine group law on y^2 = x^3 + u^2 x^2 + 2uv x + v^2."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    a2 = u * u % p
    a4 = 2 * u * v % p
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) % p
        lam = lam * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) % p * inv(x2 - x1, p) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def three_formula(u, v, x, y, p):
    s2 = div(3 * x * x + 2 * u * u * x + 2 * u * v, 2 * y, p)
    x2 = (s2 * s2 - u * u - 2 * x) % p
    y2 = (s2 * (x - x2) - y) % p
    s3 = div(y2 - y, x2 - x, p)
    x3 = (s3 * s3 - u * u - x2 - x) % p
    y3 = (s3 * (x2 - x3) - y2) % p
    return (x2, y2), (x3, y3)


def enumerate_points(curve_fn, u, v, p):
    pts = []
    for x in range(p):
        for y in range(p):
            if curve_fn(u, v, x, y, p):
                pts.append((x, y))
    return pts


def check_curves():
    violations = 0
    curves_tested = 0
    points_E = points_Ep = 0
    phi_checks = dual_checks = tripling_checks = 0
    disc_checks = 0
    for p, u, v in PARAMS:
        curves_tested += 1
        # Assumptions of the theorem (p > 3, beta=2,3 units in F_p).
        if p <= 3 or u % p == 0 or v % p == 0:
            violations += 1
            continue
        delta = (27 * v - 4 * pow(u, 3, p)) % p
        dE = (-16 * pow(v, 3, p) * delta) % p
        dEp = (-16 * v * pow(delta, 3, p)) % p
        disc_checks += 1
        if delta == 0 or dE == 0 or dEp == 0:
            violations += 1
        Epts = enumerate_points(curveE, u, v, p)
        Eppts = enumerate_points(curveEp, u, v, p)
        points_E += len(Epts)
        points_Ep += len(Eppts)
        for (x, y) in Epts:
            if x % p == 0:
                continue
            X = phiX(u, v, x, p)
            Y = phiY(u, v, x, y, p)
            phi_checks += 1
            if not curveEp(u, v, X, Y, p):
                violations += 1
            if Dfunc(u, X, p) != 0:
                xh = phiDualX(u, v, X, p)
                yh = phiDualY(u, v, X, Y, p)
                dual_checks += 1
                if not curveE(u, v, xh, yh, p):
                    violations += 1
            # Exact affine tripling composition under all side conditions.
            if y % p != 0 and Dfunc(u, X, p) != 0:
                try:
                    (x2, y2), _ = three_formula(u, v, x, y, p)
                    # denominator check twoX != x can be tested before
                    # computing slopeAdd; handle zero denominator explicitly.
                    if (x2 - x) % p == 0:
                        continue
                    (_, _), (tx, ty) = three_formula(u, v, x, y, p)
                except ZeroDivisionError:
                    continue
                tripling_checks += 1
                # Direct group-law [2]P + P.
                P = (x, y)
                P2 = ec_add(P, P, u, v, p)
                P3 = ec_add(P2, P, u, v, p)
                xh = phiDualX(u, v, X, p)
                yh = phiDualY(u, v, X, Y, p)
                if P2 is None or P3 is None:
                    violations += 1
                elif (tx, ty) != P3 or (xh, yh) != P3:
                    violations += 1
        # Independent dual-map check on every E' point with D(X) != 0.
        for (X, Y) in Eppts:
            if Dfunc(u, X, p) == 0:
                continue
            xh = phiDualX(u, v, X, p)
            yh = phiDualY(u, v, X, Y, p)
            dual_checks += 1
            if not curveE(u, v, xh, yh, p):
                violations += 1
    return {
        "curves_tested": curves_tested,
        "discriminant_checks": disc_checks,
        "points_E_enumerated": points_E,
        "points_Ep_enumerated": points_Ep,
        "phi_map_checks": phi_checks,
        "phi_dual_map_checks": dual_checks,
        "tripling_checks": tripling_checks,
        "curve_violations": violations,
    }


def check_transfer():
    groups_tested = 0
    instances = 0
    collision_checks = 0
    order_checks = 0
    equiv_checks = 0
    violations = 0
    for r in (5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 25):
        if r % 3 == 0 or r < 1:
            continue
        groups_tested += 1
        for a in range(r):
            for b in range(r):
                if (b * a) % r != 3 % r:
                    continue
                instances += 1
                # f(x)=a*x, g(y)=b*y, P=1 in Z/r.
                # Injectivity of f on Z/r.
                seen = {}
                for x in range(r):
                    fx = (a * x) % r
                    if fx in seen and seen[fx] != x:
                        violations += 1
                    seen[fx] = x
                    collision_checks += 1
                if len(seen) != r:
                    violations += 1
                # Order of f(1)=a mod r must be r.
                order = 1
                while order <= r and (order * a) % r != 0:
                    order += 1
                order_checks += 1
                if order != r:
                    violations += 1
                # Q = nP iff f(Q)=n f(P) for every Q,n.
                for n in range(r):
                    nf = (n * a) % r
                    for q in range(r):
                        lhs = (q == n % r)
                        rhs = ((a * q) % r == nf)
                        equiv_checks += 1
                        if lhs != rhs:
                            violations += 1
    return {
        "transfer_groups_tested": groups_tested,
        "transfer_instances": instances,
        "transfer_collision_checks": collision_checks,
        "transfer_order_checks": order_checks,
        "transfer_equiv_checks": equiv_checks,
        "transfer_violations": violations,
    }


def main():
    c = check_curves()
    t = check_transfer()
    out = {
        "task": "T-11125",
        "ok": c["curve_violations"] == 0 and t["transfer_violations"] == 0,
    }
    out.update(c)
    out.update(t)
    total_viol = c["curve_violations"] + t["transfer_violations"]
    out["total_violations"] = total_viol
    print("T-11125 Velu 3-isogeny and coprime-degree transfer verifier")
    print(f"curves={c['curves_tested']} phi={c['phi_map_checks']} "
          f"dual={c['phi_dual_map_checks']} tripling={c['tripling_checks']} "
          f"transfer_instances={t['transfer_instances']} "
          f"violations={total_viol} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
