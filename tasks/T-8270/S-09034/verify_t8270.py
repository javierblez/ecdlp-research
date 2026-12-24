#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8270 (ECDLP.R395J0.H2):
CM phi-commutativity of j = 0 tripling modulo beta^3 - 1 on live secp256k1.

Verifies:
  1. secp256k1 basepoint G on curve with genuinely unreduced [r]G = O, [r-1]G = -G,
     beta^2 + beta + 1 == 0 mod p, lam^2 + lam + 1 == 0 mod r, and phi(G) == [lam]G;
  2. across 50 deterministic points P = [k]G:
     - H2 divisibility congruences N3(b, (beta*x)^3) == N3(b, x^3) mod p and
       beta * D3(b, beta*x) == D3(b, x) mod p;
     - full-point commutativity [3]phi(P) == phi([3]P) in both (x, y) coordinates;
     - full-point commutativity [3]phi^2(P) == phi^2([3]P) in both (x, y) coordinates;
     - rational abscissa equivariance x_3(beta*x) == beta * x_3(x) mod p.

Emits flat, timing-free ECDLP_RESULT_JSON. No general o(sqrt(r)) claim.
"""

import hashlib
import json

# SEC 2 secp256k1 parameters & GLV endomorphism constants
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
NUM_POINTS = 50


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
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def phi(pt):
    if pt is None:
        return None
    return ((BETA * pt[0]) % P, pt[1])


def N3(u: int) -> int:
    return (pow(u, 3, P) - 96 * B * pow(u, 2, P) + 48 * B * B * u + 64 * B * B * B) % P


def D3(x: int) -> int:
    u = pow(x, 3, P)
    return (9 * pow(x, 2, P) * pow((u + 4 * B) % P, 2, P)) % P


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (R - 3))


def main():
    violations = 0

    g_on = on_curve(G)
    negG = (G[0], (-G[1]) % P)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == negG
    beta_ok = (BETA != 1) and ((BETA * BETA + BETA + 1) % P == 0) and (pow(BETA, 3, P) == 1)
    lam_ok = (LAM != 1) and ((LAM * LAM + LAM + 1) % R == 0)
    phi_G_eq_lam_G = phi(G) == ec_mul_unreduced(LAM, G)
    if not (g_on and rG_O and rm1G_negG and beta_ok and lam_ok and phi_G_eq_lam_G):
        violations += 1

    h2_num_ok = 0
    h2_den_ok = 0
    rational_comm_ok = 0
    full_phi_comm_ok = 0
    full_phi2_comm_ok = 0

    for idx in range(NUM_POINTS):
        k = det_scalar(f"T-8270:pt:{idx}")
        Pt = ec_mul_unreduced(k, G)
        assert Pt is not None and on_curve(Pt)
        x = Pt[0]
        bx = (BETA * x) % P

        n_x = N3(pow(x, 3, P))
        n_bx = N3(pow(bx, 3, P))
        d_x = D3(x)
        d_bx = D3(bx)

        if n_bx == n_x:
            h2_num_ok += 1
        else:
            violations += 1
        if (BETA * d_bx) % P == d_x:
            h2_den_ok += 1
        else:
            violations += 1

        x3_x = (n_x * pow(d_x, -1, P)) % P
        x3_bx = (n_bx * pow(d_bx, -1, P)) % P
        if x3_bx == (BETA * x3_x) % P:
            rational_comm_ok += 1
        else:
            violations += 1

        P3 = ec_add(ec_add(Pt, Pt), Pt)
        phiP = phi(Pt)
        P3_phi = ec_add(ec_add(phiP, phiP), phiP)
        if P3_phi == phi(P3) and P3_phi[0] == x3_bx:
            full_phi_comm_ok += 1
        else:
            violations += 1

        phi2P = phi(phiP)
        P3_phi2 = ec_add(ec_add(phi2P, phi2P), phi2P)
        if P3_phi2 == phi(phi(P3)):
            full_phi2_comm_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8270",
        "theorem": "ECDLP.R395J0.H2",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "points_tested": NUM_POINTS,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "beta_cube_root_ok": beta_ok,
        "lam_cube_root_ok": lam_ok,
        "phi_G_eq_lam_G": phi_G_eq_lam_G,
        "h2_num_ok": h2_num_ok,
        "h2_den_ok": h2_den_ok,
        "rational_comm_ok": rational_comm_ok,
        "full_phi_comm_ok": full_phi_comm_ok,
        "full_phi2_comm_ok": full_phi2_comm_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and h2_num_ok == NUM_POINTS
            and h2_den_ok == NUM_POINTS
            and rational_comm_ok == NUM_POINTS
            and full_phi_comm_ok == NUM_POINTS
            and full_phi2_comm_ok == NUM_POINTS
        ),
    }

    print(
        f"T-8270 CM phi-tripling verifier on secp256k1: num={h2_num_ok}/{NUM_POINTS}, "
        f"den={h2_den_ok}/{NUM_POINTS}, [3]phi=phi[3]={full_phi_comm_ok}/{NUM_POINTS}, "
        f"[3]phi^2=phi^2[3]={full_phi2_comm_ok}/{NUM_POINTS}, violations={violations}"
    )
    assert out["ok"], "Verification failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
