#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8269 (ECDLP.R395J0.H1):
j = 0 tripling abscissa equivalence between division polynomials and dual 3-isogeny
on live secp256k1 (p = 2^256 - 2^32 - 977, y^2 = x^3 + 7).

Verifies:
  1. secp256k1 basepoint G on curve with genuinely unreduced [r]G = O and [r-1]G = -G;
  2. across 50 deterministic points P = [k]G:
     - exact H1 numerator identity 9*u*(u+4b)^2 - 8*y^2*(u^2+20bu-8b^2) == N3(b,u) == (u+4b)^3 - 108*b*u^2;
     - division-polynomial tripling abscissa x - psi_2*psi_4/psi_3^2 == x([3]P);
     - rational formula N3(b, x^3) / D3(b, x) == x([3]P);
     - dual Velu 3-isogeny composition psi_hat(psi(x(P))) == x([3]P);
  3. 10 iterated 4-step tripling chains [3^4]P = [81]P matching affine [81]P.

Emits flat, timing-free ECDLP_RESULT_JSON. No general o(sqrt(r)) claim.
"""

import hashlib
import json

# SEC 2 secp256k1 parameters
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0
B = 7
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
NUM_POINTS = 50
NUM_CHAINS = 10


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Genuinely unreduced binary double-and-add (never reduces k mod R)."""
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def tripling_x_rational(x: int) -> int:
    u = pow(x, 3, P)
    num = (pow(u, 3, P) - 96 * B * pow(u, 2, P) + 48 * B * B * u + 64 * B * B * B) % P
    den = (9 * pow(x, 2, P) * pow((u + 4 * B) % P, 2, P)) % P
    return (num * pow(den, -1, P)) % P


def tripling_x_divpoly(x: int, y: int) -> int:
    u = pow(x, 3, P)
    psi2 = (2 * y) % P
    psi3 = (3 * x * (u + 4 * B)) % P
    psi4 = (4 * y * (u * u + 20 * B * u - 8 * B * B)) % P
    return (x - (psi2 * psi4) * pow((psi3 * psi3) % P, -1, P)) % P


def tripling_x_dual_3isogeny(x: int) -> int:
    u = pow(x, 3, P)
    xp = ((u + 4 * B) * pow((x * x) % P, -1, P)) % P
    num = (pow(xp, 3, P) - 108 * B) % P
    den = (9 * xp * xp) % P
    return (num * pow(den, -1, P)) % P


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (R - 3))


def main():
    violations = 0
    g_on = on_curve(G)
    negG = (G[0], (-G[1]) % P)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    h1_ok = 0
    divpoly_ok = 0
    rational_ok = 0
    dual_iso_ok = 0
    chain_ok = 0

    for idx in range(NUM_POINTS):
        k = det_scalar(f"T-8269:pt:{idx}")
        Pt = ec_mul_unreduced(k, G)
        assert Pt is not None and on_curve(Pt)
        x, y = Pt
        u = pow(x, 3, P)

        lhs = (9 * u * pow(u + 4 * B, 2, P) - 8 * (y * y % P) * (u * u + 20 * B * u - 8 * B * B)) % P
        mid = (pow(u, 3, P) - 96 * B * pow(u, 2, P) + 48 * B * B * u + 64 * B * B * B) % P
        rhs = (pow(u + 4 * B, 3, P) - 108 * B * pow(u, 2, P)) % P
        if lhs == mid == rhs:
            h1_ok += 1
        else:
            violations += 1

        P3 = ec_add(ec_add(Pt, Pt), Pt)
        assert P3 is not None and on_curve(P3)
        x3_aff = P3[0]

        if tripling_x_divpoly(x, y) == x3_aff:
            divpoly_ok += 1
        else:
            violations += 1
        if tripling_x_rational(x) == x3_aff:
            rational_ok += 1
        else:
            violations += 1
        if tripling_x_dual_3isogeny(x) == x3_aff:
            dual_iso_ok += 1
        else:
            violations += 1

    for idx in range(NUM_CHAINS):
        k = det_scalar(f"T-8269:chain:{idx}")
        Pt = ec_mul_unreduced(k, G)
        x_cur = Pt[0]
        for _ in range(4):
            x_cur = tripling_x_rational(x_cur)
        P81 = ec_mul_unreduced(81, Pt)
        if P81 is not None and x_cur == P81[0]:
            chain_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8269",
        "theorem": "ECDLP.R395J0.H1",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "points_tested": NUM_POINTS,
        "chains_tested": NUM_CHAINS,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "h1_identity_ok": h1_ok,
        "divpoly_tripling_ok": divpoly_ok,
        "rational_tripling_ok": rational_ok,
        "dual_3isogeny_ok": dual_iso_ok,
        "chain_81P_ok": chain_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and h1_ok == NUM_POINTS
            and divpoly_ok == NUM_POINTS
            and rational_ok == NUM_POINTS
            and dual_iso_ok == NUM_POINTS
            and chain_ok == NUM_CHAINS
        ),
    }

    print(
        f"T-8269 j=0 tripling verifier on secp256k1: H1={h1_ok}/{NUM_POINTS}, "
        f"divpoly={divpoly_ok}/{NUM_POINTS}, rational={rational_ok}/{NUM_POINTS}, "
        f"dual3iso={dual_iso_ok}/{NUM_POINTS}, chains={chain_ok}/{NUM_CHAINS}, violations={violations}"
    )
    assert out["ok"], "Verification failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
