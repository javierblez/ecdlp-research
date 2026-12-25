#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8567 (ECDLP.R374.H2):
exact automorphism orbits over F_1009 (p = 1 mod 12) for:
  - generic curve E: y^2 = x^3 + 3x + 7 (j = 930 not in {0,1728}): |Aut|=2
  - j=1728 curve y^2 = x^3 + x: |Aut|=4 (quartic scaling automorphisms)
  - j=0 curve y^2 = x^3 + 7: |Aut|=6 (sextic scaling automorphisms).
Checks scaling automorphisms phi_u(x,y)=(u^2*x,u^3*y) for all u in F_p^*
preserving E_{a,b}; computes exact orbit decomposition of every point in
E(F_p) and verifies all orbits have the claimed sizes (including 2-,4-,6-point
orbits).  Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json

P = 1009


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def enumerate_points(a, b, p, sq):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs in sq:
            y = sq[rhs]
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def phi_u(u, P, p):
    if P is None:
        return None
    x, y = P
    return ((u * u % p) * x % p, (pow(u, 3, p) * y) % p)


def curve_j(a, b, p):
    disc = (4 * pow(a, 3, p) + 27 * b * b) % p
    if disc == 0:
        return None, disc
    j = 1728 * 4 * pow(a, 3, p) % p * pow(disc, -1, p) % p
    return j, disc


def orbit_analysis(a, b, p, sq):
    pts = enumerate_points(a, b, p, sq)
    us = [u for u in range(1, p)
          if (pow(u, 4, p) * a - a) % p == 0
          and (pow(u, 6, p) * b - b) % p == 0]
    # Verify each u is a genuine curve automorphism on every affine point.
    aut_action_ok = 0
    for u in us:
        for P in pts:
            if P is None:
                continue
            Q = phi_u(u, P, p)
            if on_curve(Q, a, b, p):
                aut_action_ok += 1
    seen = set()
    orbit_counts = {}
    fixed_points = 0
    for P in pts:
        if P in seen:
            continue
        orb = set()
        for u in us:
            orb.add(phi_u(u, P, p))
        for Q in orb:
            seen.add(Q)
        orbit_counts[len(orb)] = orbit_counts.get(len(orb), 0) + 1
        if len(orb) == 1:
            fixed_points += 1
    total_points = sum(k * v for k, v in orbit_counts.items())
    return {
        "pts": pts,
        "us": us,
        "aut_count": len(us),
        "orbit_counts": orbit_counts,
        "total_points": total_points,
        "aut_action_ok": aut_action_ok,
    }


def main():
    violations = 0
    p = P
    p_ok = is_prime(p) and (p % 12 == 1)
    if not p_ok:
        violations += 1
    sq = sqrt_table(p)
    i_root = next(x for x in range(2, p) if (x * x + 1) % p == 0)
    omega = next(x for x in range(2, p) if (x * x - x + 1) % p == 0)
    root_ok = (
        (i_root * i_root + 1) % p == 0
        and (omega * omega - omega + 1) % p == 0
        and pow(omega, 6, p) == 1
        and pow(omega, 3, p) == p - 1
    )
    if not root_ok:
        violations += 1

    curves = [
        ("generic", 3, 7, 2),
        ("j1728", 1, 0, 4),
        ("j0", 0, 7, 6),
    ]
    out = {
        "task": "T-8567",
        "theorem": "ECDLP.R374.H2",
        "p": p,
        "p_mod12": p % 12,
        "i_root": i_root,
        "omega_primitive6": omega,
        "root_ok": root_ok,
        "no_security_claim": True,
    }

    for name, a, b, expected_aut in curves:
        j, disc = curve_j(a, b, p)
        res = orbit_analysis(a, b, p, sq)
        counts = res["orbit_counts"]
        # Verify exact expected distribution.
        if name == "generic":
            expected_dist = {1: 2, 2: 475}
            j_ok = (j is not None and j != 0 and j != 1728 % p)
        elif name == "j1728":
            expected_dist = {1: 2, 2: 1, 4: 259}
            j_ok = (j == 1728 % p)
        else:
            expected_dist = {1: 1, 2: 1, 6: 171}
            j_ok = (j == 0)
        ok = (
            disc != 0
            and j_ok
            and res["aut_count"] == expected_aut
            and counts == expected_dist
            and res["total_points"] == len(res["pts"])
            and res["aut_action_ok"] == (len(res["pts"]) - 1) * res["aut_count"]
        )
        if not ok:
            violations += 1
        prefix = name
        out[f"{prefix}_a"] = a
        out[f"{prefix}_b"] = b
        out[f"{prefix}_j"] = j
        out[f"{prefix}_disc_nonzero"] = disc != 0
        out[f"{prefix}_order_E"] = len(res["pts"])
        out[f"{prefix}_aut_count"] = res["aut_count"]
        out[f"{prefix}_aut_action_ok_checks"] = res["aut_action_ok"]
        out[f"{prefix}_orbit_size1"] = counts.get(1, 0)
        out[f"{prefix}_orbit_size2"] = counts.get(2, 0)
        out[f"{prefix}_orbit_size3"] = counts.get(3, 0)
        out[f"{prefix}_orbit_size4"] = counts.get(4, 0)
        out[f"{prefix}_orbit_size6"] = counts.get(6, 0)
        out[f"{prefix}_exact_orbit_distribution_ok"] = ok

    out["all_roots_ok"] = root_ok
    out["all_curves_orbit_checks_ok"] = (
        out["generic_exact_orbit_distribution_ok"]
        and out["j1728_exact_orbit_distribution_ok"]
        and out["j0_exact_orbit_distribution_ok"]
    )
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and p_ok
        and root_ok
        and out["all_curves_orbit_checks_ok"]
        and out["generic_orbit_size2"] > 0
        and out["j1728_orbit_size4"] > 0
        and out["j0_orbit_size6"] > 0
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8567 automorphism orbit verifier over F_1009.")
    print(
        f"generic aut={out['generic_aut_count']} orbits={out['generic_orbit_size2']}x2; "
        f"j1728 aut={out['j1728_aut_count']} orbits={out['j1728_orbit_size4']}x4; "
        f"j0 aut={out['j0_aut_count']} orbits={out['j0_orbit_size6']}x6; "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
