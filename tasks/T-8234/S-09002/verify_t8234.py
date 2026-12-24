#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8234 (ECDLP.R360.H3):
Semaev f_3(x, x, x3) diagonal degeneration recovering point doubling.

Verifies on NIST P-256 and on the synthetic curve E: y^2 = x^3 - 3x + 5
over p = 1000003:
  1. f_3(x(P), x(P), x([2]P)) = 0 for 50/50 deterministic points P;
  2. exact diagonal degeneration identity
     f_3(x, x, x3) = ((x^2 - a)^2 - 8*b*x) - 4*(x^3 + a*x + b)*x3
     mod p for 50/50 test pairs (including x3 = x([2]P) and deterministic
     arbitrary x3 values);
  3. primality/nonsingularity and, on NIST P-256, unreduced [r]G = O and
     [r-1]G = -G.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = (P256_P - 3) % P256_P
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
SYN_P = 1000003
SYN_A = (SYN_P - 3) % SYN_P
SYN_B = 5
NUM_POINTS = 50


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r0 = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r0 = i, (b * b) % p, (t * b * b) % p, (r0 * b) % p
    return r0


def on_curve(pt, a, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P1, P2, a, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt, a, p):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return acc


def semaev3(a, b, x1, x2, x3, p):
    return (
        pow((x1 - x2) % p, 2, p) * pow(x3, 2, p)
        - 2 * (((x1 + x2) % p) * ((x1 * x2 + a) % p) + 2 * b) * x3
        + (pow((x1 * x2 - a) % p, 2, p) - 4 * b * (x1 + x2))
    ) % p


def diag_rhs(a, b, x, x3, p):
    return (
        pow((x * x - a) % p, 2, p)
        - 8 * b * x
        - 4 * (x * x * x + a * x + b) * x3
    ) % p


def det_scalar(label, mod_val):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (mod_val - 3))


def main():
    violations = 0
    # --- NIST P-256 ---
    g_on = on_curve(P256_G, P256_A, P256_B, P256_P)
    negG = (P256_G[0], (-P256_G[1]) % P256_P)
    rG_O = ec_mul_unreduced(P256_R, P256_G, P256_A, P256_P) is None
    rm1G_negG = ec_mul_unreduced(P256_R - 1, P256_G, P256_A, P256_P) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    p256_zero_ok = 0
    p256_diag_ok = 0
    for idx in range(NUM_POINTS):
        k = det_scalar(f"T-8234:p256:{idx}", P256_R)
        Pt = ec_mul_unreduced(k, P256_G, P256_A, P256_P)
        assert Pt is not None and on_curve(Pt, P256_A, P256_B, P256_P)
        x = Pt[0]
        dbl = ec_add(Pt, Pt, P256_A, P256_P)
        assert dbl is not None and on_curve(dbl, P256_A, P256_B, P256_P)
        x2 = dbl[0]
        if semaev3(P256_A, P256_B, x, x, x2, P256_P) == 0:
            p256_zero_ok += 1
        else:
            violations += 1
        h = hashlib.sha256(f"T-8234:p256:x3:{idx}".encode("ascii")).digest()
        xr = int.from_bytes(h, "big") % P256_P
        if (
            semaev3(P256_A, P256_B, x, x, xr, P256_P)
            == diag_rhs(P256_A, P256_B, x, xr, P256_P)
            and semaev3(P256_A, P256_B, x, x, x2, P256_P)
            == diag_rhs(P256_A, P256_B, x, x2, P256_P)
        ):
            p256_diag_ok += 1
        else:
            violations += 1

    # --- Synthetic curve y^2 = x^3 - 3x + 5 over p = 1000003 ---
    syn_p_prime = is_prime(SYN_P)
    syn_disc = (-16 * (4 * pow(SYN_A, 3, SYN_P) + 27 * pow(SYN_B, 2, SYN_P))) % SYN_P
    if not (syn_p_prime and syn_disc != 0):
        violations += 1

    syn_pts = []
    seen = set()
    ctr = 0
    while len(syn_pts) < NUM_POINTS:
        h = hashlib.sha256(f"T-8234:syn:pt:{ctr}".encode("ascii")).digest()
        ctr += 1
        x = int.from_bytes(h[:8], "big") % SYN_P
        rhs = (x * x * x + SYN_A * x + SYN_B) % SYN_P
        y = sqrt_mod(rhs, SYN_P)
        if y is None or y == 0:
            continue
        if h[8] & 1:
            y = (-y) % SYN_P
        pt = (x, y)
        if pt in seen:
            continue
        assert on_curve(pt, SYN_A, SYN_B, SYN_P)
        seen.add(pt)
        syn_pts.append(pt)

    syn_zero_ok = 0
    syn_diag_ok = 0
    for idx, Pt in enumerate(syn_pts):
        x = Pt[0]
        dbl = ec_add(Pt, Pt, SYN_A, SYN_P)
        assert dbl is not None and on_curve(dbl, SYN_A, SYN_B, SYN_P)
        x2 = dbl[0]
        if semaev3(SYN_A, SYN_B, x, x, x2, SYN_P) == 0:
            syn_zero_ok += 1
        else:
            violations += 1
        h = hashlib.sha256(f"T-8234:syn:x3:{idx}".encode("ascii")).digest()
        xr = int.from_bytes(h, "big") % SYN_P
        if (
            semaev3(SYN_A, SYN_B, x, x, xr, SYN_P)
            == diag_rhs(SYN_A, SYN_B, x, xr, SYN_P)
            and semaev3(SYN_A, SYN_B, x, x, x2, SYN_P)
            == diag_rhs(SYN_A, SYN_B, x, x2, SYN_P)
        ):
            syn_diag_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8234",
        "theorem": "ECDLP.R360.H3",
        "p256_points_tested": NUM_POINTS,
        "p256_f3_diag_zero_ok": p256_zero_ok,
        "p256_diagonal_identity_ok": p256_diag_ok,
        "p256_basepoint_on_curve": g_on,
        "p256_unreduced_rG_eq_O": rG_O,
        "p256_unreduced_rm1G_eq_negG": rm1G_negG,
        "p256_p_hex": hex(P256_P),
        "synthetic_p": SYN_P,
        "synthetic_p_prime": syn_p_prime,
        "synthetic_discriminant_mod_p": syn_disc,
        "synthetic_a": SYN_A,
        "synthetic_b": SYN_B,
        "synthetic_points_tested": len(syn_pts),
        "synthetic_f3_diag_zero_ok": syn_zero_ok,
        "synthetic_diagonal_identity_ok": syn_diag_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and p256_zero_ok == NUM_POINTS
            and p256_diag_ok == NUM_POINTS
            and syn_zero_ok == NUM_POINTS
            and syn_diag_ok == NUM_POINTS
        ),
    }
    print("T-8234 Semaev diagonal degeneration verifier: NIST P-256 + synthetic p=1000003.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
