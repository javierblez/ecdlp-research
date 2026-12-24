#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8341 (ECDLP.R367.H2):
inverse birational map and round-trips between Curve25519 and Ed25519.

Over p = 2^255 - 19, Curve25519 Montgomery y^2 = x^3 + 486662*x^2 + x and
Ed25519 twisted Edwards -X^2 + Y^2 = 1 + d*X^2*Y^2 with
d = -121665/121666 mod p.  With c^2 = -486664 mod p, the maps are
  Montgomery -> Ed25519:  X = c*x/y,  Y = (x-1)/(x+1)
  Ed25519 -> Montgomery:  x = (1+Y)/(1-Y),  y = c*x/X
Verifies:
  1. p prime, c^2=-486664, Ed25519 parameter d;
  2. 50 deterministic Curve25519 points map to Ed25519 and round-trip back;
  3. 50 deterministic Ed25519 points map to Curve25519 and round-trip back;
  4. the inverse H2 polynomial identity mod p on 50 points.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = (1 << 255) - 19
A = 486662
A_ED = 486664
D_ED_MONT = 486660
D_ED25519 = (-121665 * pow(121666, -1, P)) % P
NUM_POINTS = 50
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(n):
    n %= P
    if n == 0:
        return 0
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    q = P - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (P - 1) // 2, P) != P - 1:
        z += 1
    m, c, t, r = s, pow(z, q, P), pow(n, q, P), pow(n, (q + 1) // 2, P)
    while t != 1:
        i, tt = 1, (t * t) % P
        while tt != 1:
            tt = (tt * tt) % P
            i += 1
        b = pow(c, 1 << (m - i - 1), P)
        m, c, t, r = i, (b * b) % P, (t * b * b) % P, (r * b) % P
    return r


def on_mont(pt):
    x, y = pt
    return (y * y - (x * x * x + A * x * x + x)) % P == 0


def on_ed(pt):
    X, Y = pt
    return (-X * X + Y * Y - (1 + D_ED25519 * X * X * Y * Y)) % P == 0


def det_fp(label):
    chunks = []
    ctr = 0
    while len(chunks) * 32 < 32:
        chunks.append(hashlib.sha256(f"{label}:{ctr}".encode("ascii")).digest())
        ctr += 1
    return int.from_bytes(b"".join(chunks), "big") % P


def mont_to_ed(pt, c):
    x, y = pt
    X = (c * x * pow(y, -1, P)) % P
    Y = ((x - 1) * pow((x + 1) % P, -1, P)) % P
    return (X, Y)


def ed_to_mont(pt, c):
    X, Y = pt
    x = ((1 + Y) * pow((1 - Y) % P, -1, P)) % P
    y = (c * x * pow(X, -1, P)) % P
    return (x, y)


def main():
    violations = 0
    p_prime = is_probable_prime(P)
    c = sqrt_mod((-A_ED) % P)
    c_ok = (c is not None and (c * c) % P == (-A_ED) % P)
    if not (p_prime and c_ok):
        violations += 1
    # Check derived twisted Edwards coefficient relation a_ed*d' = -d_raw.
    dprime_ok = (A_ED * D_ED25519) % P == (-D_ED_MONT) % P
    if not dprime_ok:
        violations += 1

    # (A) 50 Curve25519 points -> Ed25519 -> Curve25519 round-trips.
    mont_roundtrip_ok = 0
    mont_to_ed_on_curve_ok = 0
    mont_pts = []
    ctr = 0
    while len(mont_pts) < NUM_POINTS:
        x = det_fp(f"T-8341:mont:{ctr}")
        ctr += 1
        if x in (0, P - 1):
            continue
        rhs = (x**3 + A * x * x + x) % P
        y = sqrt_mod(rhs)
        if y is None or y == 0:
            continue
        pt = (x, y)
        if on_mont(pt) and pt not in mont_pts:
            mont_pts.append(pt)
    for pt in mont_pts:
        ed_pt = mont_to_ed(pt, c)
        if on_ed(ed_pt):
            mont_to_ed_on_curve_ok += 1
        else:
            violations += 1
        back = ed_to_mont(ed_pt, c)
        if back == pt and on_mont(back):
            mont_roundtrip_ok += 1
        else:
            violations += 1

    # (B) 50 Ed25519 points -> Curve25519 -> Ed25519 round-trips.
    ed_roundtrip_ok = 0
    ed_to_mont_on_curve_ok = 0
    ed_pts = []
    ctr = 0
    while len(ed_pts) < NUM_POINTS:
        X = det_fp(f"T-8341:ed:{ctr}")
        ctr += 1
        if X == 0:
            continue
        # -X^2 + Y^2 = 1 + d X^2 Y^2 -> Y^2*(1 - d X^2) = 1 + X^2
        den = (1 - D_ED25519 * X * X) % P
        if den == 0:
            continue
        Y = sqrt_mod(((1 + X * X) * pow(den, -1, P)) % P)
        if Y is None:
            continue
        pt = (X, Y)
        if on_ed(pt) and pt not in ed_pts:
            ed_pts.append(pt)
    for pt in ed_pts:
        mont_pt = ed_to_mont(pt, c)
        if on_mont(mont_pt):
            ed_to_mont_on_curve_ok += 1
        else:
            violations += 1
        back = mont_to_ed(mont_pt, c)
        if back == pt and on_ed(back):
            ed_roundtrip_ok += 1
        else:
            violations += 1

    # (C) H2 cleared inverse birational identity modulo p on 50 points.
    h2_ok = 0
    for X, Y in ed_pts:
        a = (-1) % P
        d = D_ED25519
        u = X
        v = Y
        lhs = (4 * (1 + v) * (1 + v) * (1 - v)) % P
        rhs = (
            u * u * (
                (a - d) * (1 + v) ** 3
                + 2 * (a + d) * (1 + v) ** 2 * (1 - v)
                + (a - d) * (1 + v) * (1 - v) ** 2
            )
        ) % P
        if lhs == rhs:
            h2_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8341",
        "theorem": "ECDLP.R367.H2",
        "p_bits": P.bit_length(),
        "p_probable_prime": p_prime,
        "c_squared_eq_minus_486664": c_ok,
        "derived_ed25519_d_relation_ok": dprime_ok,
        "curve25519_points_tested": NUM_POINTS,
        "mont_to_ed_on_curve_ok": mont_to_ed_on_curve_ok,
        "mont_ed_mont_roundtrips_ok": mont_roundtrip_ok,
        "ed25519_points_tested": NUM_POINTS,
        "ed_to_mont_on_curve_ok": ed_to_mont_on_curve_ok,
        "ed_mont_ed_roundtrips_ok": ed_roundtrip_ok,
        "h2_cleared_identity_mod_p_ok": h2_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and mont_to_ed_on_curve_ok == NUM_POINTS
            and mont_roundtrip_ok == NUM_POINTS
            and ed_to_mont_on_curve_ok == NUM_POINTS
            and ed_roundtrip_ok == NUM_POINTS
            and h2_ok == NUM_POINTS
        ),
    }
    print("T-8341 Curve25519<->Ed25519 inverse birational round-trip verifier: 50+50 points.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
