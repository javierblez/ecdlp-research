#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8332 (ECDLP.R366.H3):
birational map from Jacobi quartic to Weierstrass cubic is a group isomorphism.

Over the Jacobi quartic y^2 = d*x^4 + 2*a*x^2 + 1 with d=5, a=3, p=1000003:
  S = 2*(y + 1) + 2*a*x^2
  (U, V) = (S / x^2, 2*S / x^3)
maps onto V^2 = U^3 - 4a U^2 + 4(a^2 - d) U.

Verifies:
  1. p prime, d non-square, and 50 deterministic curve points P_i with x!=0;
  2. S identity (2S)^2 = S^3 - 4a x^2 S^2 + 4(a^2-d) x^4 S on 50/50 points;
  3. mapped points lie on the Weierstrass cubic 50/50;
  4. map(P_i) inverse-roundtrips to P_i 50/50;
  5. group homomorphism map(P_i + P_{i+1}) = map(P_i) + map(P_{i+1}) on
     50/50 point pairs (including any identity output).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 1000003
D = 5
A = 3
NUM_POINTS = 50
W_A2 = (-4 * A) % P
W_A4 = (4 * (A * A - D)) % P


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sqrt_mod(v):
    v %= P
    if v == 0:
        return 0
    if pow(v, (P - 1) // 2, P) != 1:
        return None
    return pow(v, (P + 1) // 4, P)


def on_curve(pt):
    x, y = pt
    return (y * y - (D * pow(x, 4, P) + 2 * A * x * x + 1)) % P == 0


def jq_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    x1x2 = (x1 * x2) % P
    dterm = (D * x1x2 * x1x2) % P
    den = (1 - dterm) % P
    nx = (x1 * y2 + y1 * x2) % P
    ny = (
        (y1 * y2 + 2 * A * x1x2) * (1 + dterm)
        + 2 * D * x1x2 * (x1 * x1 + x2 * x2)
    ) % P
    inv = pow(den, -1, P)
    return ((nx * inv) % P, (ny * inv % P) * inv % P)


def on_w(pt):
    if pt is None:
        return True
    u, v = pt
    return (v * v - (u * u * u + W_A2 * u * u + W_A4 * u)) % P == 0


def w_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    u1, v1 = P1
    u2, v2 = P2
    if u1 == u2:
        if (v1 + v2) % P == 0:
            return None
        m = ((3 * u1 * u1 + 2 * W_A2 * u1 + W_A4) * pow(2 * v1, -1, P)) % P
    else:
        m = ((v2 - v1) * pow((u2 - u1) % P, -1, P)) % P
    u3 = (m * m - W_A2 - u1 - u2) % P
    v3 = (m * (u1 - u3) - v1) % P
    return (u3, v3)


def det_point(label):
    ctr = 0
    while True:
        h = hashlib.sha256(f"{label}:{ctr}".encode("ascii")).digest()
        ctr += 1
        x = int.from_bytes(h[:8], "big") % P
        if x == 0:
            continue
        rhs = (D * pow(x, 4, P) + 2 * A * x * x + 1) % P
        y = sqrt_mod(rhs)
        if y is None or y == 0:
            continue
        if h[8] & 1:
            y = (-y) % P
        pt = (x, y)
        if not on_curve(pt):
            continue
        S = (2 * (y + 1) + 2 * A * x * x) % P
        if S == 0:
            continue
        return pt


def map_to_w(pt):
    if pt is None:
        return None
    x, y = pt
    if x == 0:
        return None if (y % P == 1) else (0, 0)
    S = (2 * (y + 1) + 2 * A * x * x) % P
    x2 = (x * x) % P
    x3 = (x2 * x) % P
    U = (S * pow(x2, -1, P)) % P
    V = (2 * S * pow(x3, -1, P)) % P
    return (U, V)


def inverse_map(U, V):
    x = (2 * U * pow(V, -1, P)) % P
    y = ((pow(U, 3, P) - 4 * (A * A - D) * U) * pow(V * V, -1, P)) % P
    return (x, y)


def main():
    violations = 0
    p_prime = is_prime(P)
    d_nonsquare = (pow(D, (P - 1) // 2, P) == P - 1)
    pts = [det_point(f"T-8332:pt:{i}") for i in range(NUM_POINTS)]
    distinct_ok = len(set(pts)) == NUM_POINTS
    oncurve_ok = sum(1 for pt in pts if on_curve(pt))
    if not (p_prime and d_nonsquare and distinct_ok and oncurve_ok == NUM_POINTS):
        violations += 1

    s_identity_ok = 0
    on_w_ok = 0
    roundtrip_ok = 0
    homomorphism_ok = 0
    for i in range(NUM_POINTS):
        P1 = pts[i]
        P2 = pts[(i + 1) % NUM_POINTS]
        x, y = P1
        S = (2 * (y + 1) + 2 * A * x * x) % P
        if (
            pow(2 * S, 2, P)
            - (pow(S, 3, P) - 4 * A * x * x * S * S + 4 * (A * A - D) * pow(x, 4, P) * S)
        ) % P == 0:
            s_identity_ok += 1
        else:
            violations += 1
        W1 = map_to_w(P1)
        W2 = map_to_w(P2)
        if W1 is not None and on_w(W1):
            on_w_ok += 1
            U, V = W1
            if V != 0 and inverse_map(U, V) == P1:
                roundtrip_ok += 1
            else:
                violations += 1
        else:
            violations += 1
        R = jq_add(P1, P2)
        WR = map_to_w(R)
        Wsum = w_add(W1, W2)
        if WR == Wsum and on_w(Wsum):
            homomorphism_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8332",
        "theorem": "ECDLP.R366.H3",
        "p": P,
        "d": D,
        "a": A,
        "p_is_prime": p_prime,
        "d_non_square": d_nonsquare,
        "points_tested": NUM_POINTS,
        "distinct_points_ok": distinct_ok,
        "points_on_curve_ok": oncurve_ok,
        "s_identity_ok": s_identity_ok,
        "mapped_points_on_weierstrass_ok": on_w_ok,
        "inverse_roundtrips_ok": roundtrip_ok,
        "group_homomorphism_pairs_ok": homomorphism_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and s_identity_ok == NUM_POINTS
            and on_w_ok == NUM_POINTS
            and roundtrip_ok == NUM_POINTS
            and homomorphism_ok == NUM_POINTS
        ),
    }
    print("T-8332 Jacobi quartic birational group-isomorphism verifier: 50 points/pairs mod 1000003.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
