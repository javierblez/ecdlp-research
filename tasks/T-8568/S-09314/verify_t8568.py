#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8568 (ECDLP.R374.H3):
exact j-invariant twist/orbit classes over F_1009 (p = 1 mod 12):
  - generic j = 930 not in {0,1728}: exactly 2 quadratic-twist classes;
  - j = 1728: exactly 4 quartic-twist classes;
  - j = 0: exactly 6 sextic-twist classes.
Uses the short-Weierstrass scaling isomorphism
(u^2*x, u^3*y): (a,b) -> (u^4*a, u^6*b) and exhaustively enumerates all
curves with the specified j.  Emits compact flat timing-free scalar
ECDLP_RESULT_JSON.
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def curve_j(a, b, p):
    disc = (4 * pow(a, 3, p) + 27 * b * b) % p
    if disc == 0:
        return None, disc
    return 1728 * 4 * pow(a, 3, p) % p * pow(disc, -1, p) % p, disc


def all_curves_with_j(j, p, sq):
    """Enumerate all (a,b) with a,b !=0, nonsingular, and j(a,b)=j != 0."""
    inv27j = pow((27 * j) % p, -1, p)
    factor = (4 * (1728 - j)) % p
    factor = factor * inv27j % p
    curves = []
    for a in range(1, p):
        a3 = pow(a, 3, p)
        b2 = factor * a3 % p
        if b2 == 0 or b2 not in sq:
            continue
        b = sq[b2]
        curves.append((a, b))
        if b != 0:
            curves.append((a, p - b))
    return sorted(set(curves))


def fourth_powers(p):
    return sorted({pow(u, 4, p) for u in range(1, p)})


def sixth_powers(p):
    return sorted({pow(u, 6, p) for u in range(1, p)})


def orbit_generic(a, b, p):
    return sorted({(pow(u, 4, p) * a % p, pow(u, 6, p) * b % p)
                   for u in range(1, p)})


def main():
    violations = 0
    p = P
    p_ok = is_prime(p) and p % 12 == 1
    if not p_ok:
        violations += 1
    sq = sqrt_table(p)
    out = {
        "task": "T-8568",
        "theorem": "ECDLP.R374.H3",
        "p": p,
        "p_mod12": p % 12,
        "no_security_claim": True,
    }

    # Generic j not in {0,1728}: quadratic-twist classes.
    a0, b0 = 3, 7
    j_generic, disc_generic = curve_j(a0, b0, p)
    same_j = all_curves_with_j(j_generic, p, sq)
    orb1 = orbit_generic(a0, b0, p)
    d = next(x for x in range(2, p) if legendre(x, p) == -1)
    twist = (d * d * a0 % p, pow(d, 3, p) * b0 % p)
    j_twist, _ = curve_j(twist[0], twist[1], p)
    orb2 = orbit_generic(twist[0], twist[1], p)
    generic_ok = (
        j_generic not in (0, 1728 % p)
        and disc_generic != 0
        and j_twist == j_generic
        and set(orb1).isdisjoint(orb2)
        and set(orb1) | set(orb2) == set(same_j)
        and len(orb1) == 504
        and len(orb2) == 504
        and len(same_j) == 1008
    )
    if not generic_ok:
        violations += 1
    out["generic_j"] = j_generic
    out["generic_nonsquare_d"] = d
    out["generic_quadratic_twist_same_j"] = j_twist == j_generic
    out["generic_same_j_curves"] = len(same_j)
    out["generic_orbit1_size"] = len(orb1)
    out["generic_orbit2_size"] = len(orb2)
    out["generic_disjoint_orbits"] = set(orb1).isdisjoint(orb2)
    out["generic_orbits_cover_all_same_j"] = (
        set(orb1) | set(orb2) == set(same_j)
    )
    out["generic_class_count"] = 2 if generic_ok else -1
    out["generic_classes_ok"] = generic_ok

    # j = 1728: curves y^2 = x^3 + a*x (b=0,a!=0), action a -> u^4*a.
    fourths = fourth_powers(p)
    asc = list(range(1, p))
    classes_1728 = []
    seen = set()
    for a in asc:
        if a in seen:
            continue
        orb = sorted({q * a % p for q in fourths})
        for x in orb:
            seen.add(x)
        classes_1728.append(orb)
    j1728_classes_ok = (
        len(classes_1728) == 4
        and all(len(orb) == 252 for orb in classes_1728)
        and len(seen) == p - 1
        and all(curve_j(a, 0, p)[0] == 1728 % p for a in asc)
    )
    if not j1728_classes_ok:
        violations += 1
    out["j1728_j"] = 1728 % p
    out["j1728_curves"] = p - 1
    out["j1728_orbit_size"] = 252
    out["j1728_class_count"] = len(classes_1728)
    out["j1728_classes_ok"] = j1728_classes_ok

    # j = 0: curves y^2 = x^3 + b (a=0,b!=0), action b -> u^6*b.
    sixths = sixth_powers(p)
    bsc = list(range(1, p))
    classes_0 = []
    seen_b = set()
    for b in bsc:
        if b in seen_b:
            continue
        orb = sorted({q * b % p for q in sixths})
        for x in orb:
            seen_b.add(x)
        classes_0.append(orb)
    j0_classes_ok = (
        len(classes_0) == 6
        and all(len(orb) == 168 for orb in classes_0)
        and len(seen_b) == p - 1
        and all(curve_j(0, b, p)[0] == 0 for b in bsc)
    )
    if not j0_classes_ok:
        violations += 1
    out["j0_j"] = 0
    out["j0_curves"] = p - 1
    out["j0_orbit_size"] = 168
    out["j0_class_count"] = len(classes_0)
    out["j0_classes_ok"] = j0_classes_ok

    out["all_twist_class_checks_ok"] = (
        generic_ok and j1728_classes_ok and j0_classes_ok
    )
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and p_ok
        and out["all_twist_class_checks_ok"]
        and out["generic_class_count"] == 2
        and out["j1728_class_count"] == 4
        and out["j0_class_count"] == 6
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8568 j-invariant rigidity and twist class verifier over F_1009.")
    print(
        f"generic(j={j_generic}): classes={out['generic_class_count']}, "
        f"j1728: classes={out['j1728_class_count']}, "
        f"j0: classes={out['j0_class_count']}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
