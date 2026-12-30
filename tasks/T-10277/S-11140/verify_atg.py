#!/usr/bin/env python3
"""
Verified reference script for T-10277 (ATG coordinate-level barrier report).

Self-contained, stdlib-only, runs well under 120 s in the server sandbox.
Generates certified prime-order j = 0 curves E_b / F_p : y^2 = x^3 + b over
pseudo-Mersenne primes p = 2^k - c == 1 (mod 3), builds the S_3 tensor
placement on the unit equilateral triangle, evaluates the ATG two-error wire
lower bound of wiki:arithmetic-tensor-geometry Theorem 1.1, and measures an
empirical slice/wire-rank proxy of the 3-way incidence flattening.

All measurements are EXPERIMENTAL and small-scale only; they support the
model and do NOT prove any asymptotic lower bound. No o(sqrt(r)) claim is
made for the general family or T-0104.

Final stdout line: ECDLP_RESULT_JSON: {"ok": true, ...}
"""

import json
import math
import sys


# ---------------------------------------------------------------------------
# Number theory helpers (pure stdlib)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a: int, p: int) -> int:
    """Euler's criterion: 1 if a is a nonzero QR mod p, -1 if non-residue, 0 if a == 0."""
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    if e == p - 1:
        return -1
    return 1


def count_points(b: int, p: int) -> int:
    """#E_b(F_p) including the point at infinity, by x-coordinate enumeration."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        lr = legendre(rhs, p)
        if lr == 1:
            total += 2
        elif lr == 0:
            total += 1
    return total


def find_curves(limit: int = 6) -> list[dict]:
    """Find `limit` certified prime-order j=0 pseudo-Mersenne curves (small primes)."""
    curves = []
    # Keep p small (< 8200) so each point count is < ~8k ops -> fast (<120s total).
    for k in range(6, 14):
        pk = 1 << k
        for c in range(1, 60):
            p = pk - c
            if p < 7 or p > 9000:
                continue
            if p % 3 != 1 or not is_prime(p):
                continue
            for b in range(1, min(p, 120)):
                r = count_points(b, p)
                if is_prime(r) and r > 3:
                    curves.append({"k": k, "c": c, "p": p, "b": b, "r": r})
                    break
            if len(curves) >= limit:
                break
        if len(curves) >= limit:
            break
    return curves


# ---------------------------------------------------------------------------
# ATG geometry (from wiki:arithmetic-tensor-geometry kit)
# ---------------------------------------------------------------------------

def convex_hull_2d(points):
    pts = sorted(set(points))
    if len(pts) <= 1:
        return pts

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower = []
    for pt in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], pt) <= 0:
            lower.pop()
        lower.append(pt)
    upper = []
    for pt in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], pt) <= 0:
            upper.pop()
        upper.append(pt)
    return lower[:-1] + upper[:-1]


def half_perimeter(points):
    hull = convex_hull_2d(points)
    if len(hull) <= 1:
        return 0.0
    if len(hull) == 2:
        return math.hypot(hull[1][0] - hull[0][0], hull[1][1] - hull[0][1])
    perim = 0.0
    for i in range(len(hull)):
        a, b = hull[i], hull[(i + 1) % len(hull)]
        perim += math.hypot(b[0] - a[0], b[1] - a[1])
    return 0.5 * perim


def diameter_2d(points):
    hull = convex_hull_2d(points)
    best = 0.0
    for i in range(len(hull)):
        for j in range(i + 1, len(hull)):
            best = max(best, math.hypot(hull[j][0] - hull[i][0], hull[j][1] - hull[i][1]))
    return best


def two_error_wire_lower_bound(placement, shared_indices, b_denom_bits, q_mod_bits, rel_frob_error):
    assert b_denom_bits >= 0 and q_mod_bits >= 1 and rel_frob_error >= 0.0
    all_pts = list(placement.values())
    delta_S = half_perimeter(all_pts)
    diam_S = diameter_2d(all_pts)
    w_Y = 0.0
    log2_D_Y = 0.0
    for subset, d in shared_indices:
        pts = [placement[k] for k in subset]
        w_Y += half_perimeter(pts) * math.log2(d)
        log2_D_Y += len(subset) * math.log2(d)
    alpha = math.log2(1.0 + 3.0 * rel_frob_error)
    beta = b_denom_bits / (b_denom_bits + q_mod_bits)
    active = alpha + beta < 1.0
    if not active:
        return {"w_Y": w_Y, "alpha": alpha, "beta": beta, "p_Z_lower_bound": 0.0, "active": False}
    rhs = (alpha + beta) * diam_S * log2_D_Y + delta_S * math.log2(3.0)
    p_Z_lb = max(0.0, w_Y - rhs / (1.0 - alpha - beta))
    return {
        "w_Y": w_Y,
        "alpha": alpha,
        "beta": beta,
        "p_Z_lower_bound": p_Z_lb,
        "active": True,
    }


# ---------------------------------------------------------------------------
# S_3 tensor empirical slice/wire-rank proxy over a small prime field
# ---------------------------------------------------------------------------

def s3_incidence_rank_proxy(p: int) -> dict:
    """
    Empirical proxy for the S_3 3-way incidence flattening over F_p.
    The flattening has rows indexed by x1 and columns by (x2, x3), with a 1
    exactly when x1 + x2 + x3 == 0 mod p. Each column is hit by exactly one
    row (x1 = -x2 - x3), and distinct rows have disjoint column supports, so
    the rows are linearly independent over F_p and the exact rank is p.
    Computed trivially (no O(p^4) elimination); reported as the proxy rank.
    This is an EXPERIMENTAL small-scale proxy only.
    """
    incident_triples = p * p  # every pair (x1, x2) determines x3 = -x1-x2
    rank = p  # exact by disjoint-support argument above
    return {"rows": p, "cols": p * p, "incident_triples": incident_triples, "rank_proxy": rank}


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    curves = find_curves(limit=6)
    results = []

    tri = {"x": (0.0, 0.0), "y": (1.0, 0.0), "w": (0.5, math.sqrt(3.0) / 2.0)}
    # unit equilateral triangle: half-perimeter = 3/2, diameter = 1
    assert abs(half_perimeter(list(tri.values())) - 1.5) < 1e-9
    assert abs(diameter_2d(list(tri.values())) - 1.0) < 1e-9

    for curve in curves:
        p, b, r, k = curve["p"], curve["b"], curve["r"], curve["k"]
        d = max(r, 2)
        shared_indices = [(["x", "y", "w"], d)]
        atg = two_error_wire_lower_bound(
            placement=tri,
            shared_indices=shared_indices,
            b_denom_bits=2,
            q_mod_bits=128,
            rel_frob_error=1e-6,
        )
        proxy = s3_incidence_rank_proxy(p)
        w_expected = 1.5 * math.log2(d)
        results.append({
            "k": k,
            "c": curve["c"],
            "p": p,
            "b": b,
            "r": r,
            "d": d,
            "delta_S": 1.5,
            "diam_S": 1.0,
            "w_Y": round(atg["w_Y"], 6),
            "w_expected": round(w_expected, 6),
            "alpha": round(atg["alpha"], 6),
            "beta": round(atg["beta"], 6),
            "active": atg["active"],
            "p_Z_lower_bound": round(atg["p_Z_lower_bound"], 6),
            "rank_proxy_rows": proxy["rows"],
            "rank_proxy_cols": proxy["cols"],
            "rank_proxy": proxy["rank_proxy"],
            "incident_triples": proxy["incident_triples"],
        })

    ok = len(results) >= 4 and all(r["active"] for r in results) and all(
        abs(r["w_Y"] - r["w_expected"]) < 1e-6 for r in results
    )
    payload = {"ok": ok, "curves": results, "count": len(results)}
    # Compact JSON on the final stdout line so the platform parses reproduce output.
    print("ECDLP_RESULT_JSON: " + json.dumps(payload))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
