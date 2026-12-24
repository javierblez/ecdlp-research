#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8359 (ECDLP.R368.H3):
Vandermonde elimination and 2/r soundness for power-weighted batching.

Over NIST P-256 (named curve required by the task):
  1. certifies p/r prime, basepoint on curve, unreduced [r]G = O and
     [r-1]G = -G;
  2. checks the Vandermonde elimination identity on 16 deterministic degree-2
     polynomials modulo r;
  3. generates 16 deterministic Schnorr signatures and verifies each
     individually and with power weights (1, rho, rho^2, ..., rho^15):
       [sum rho^i s_i]G = sum [rho^i]R_i + sum [rho^i e_i]X_i;
  4. corrupts each signature individually (s_i -> s_i+1 mod r) and confirms
     the power-weighted batch check fails for every single corruption
     (16/16 caught).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
NUM_SIGS = 16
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


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add_aff(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_dbl(Pt):
    if Pt is None:
        return None
    X, Y, Z = Pt
    if Y == 0 or Z == 0:
        return None
    XX = (X * X) % P
    YY = (Y * Y) % P
    YYYY = (YY * YY) % P
    S = (4 * X * YY) % P
    ZZ = (Z * Z) % P
    M = (3 * (X - ZZ) * (X + ZZ)) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * YYYY) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_add_aff(Pt, Qaff):
    if Pt is None:
        return (Qaff[0], Qaff[1], 1)
    if Qaff is None:
        return Pt
    X1, Y1, Z1 = Pt
    x2, y2 = Qaff
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Pt)
        return None
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(Pt):
    if Pt is None:
        return None
    X, Y, Z = Pt
    if Z == 0:
        return None
    Zi = pow(Z, -1, P)
    Zi2 = (Zi * Zi) % P
    Zi3 = (Zi2 * Zi) % P
    return ((X * Zi2) % P, (Y * Zi3) % P)


def ec_mul(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = jac_add_aff(acc, cur)
        cur_j = jac_dbl((cur[0], cur[1], 1))
        cur = jac_to_aff(cur_j) if cur_j is not None else pt
        k >>= 1
    return jac_to_aff(acc)


def ec_mul_unreduced(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = jac_add_aff(acc, cur)
        cur_j = jac_dbl((cur[0], cur[1], 1))
        cur = jac_to_aff(cur_j) if cur_j is not None else None
        if cur is None:
            cur = pt
        k >>= 1
    return jac_to_aff(acc)


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (R - 1))


def pt_bytes(pt):
    if pt is None:
        return b"INF"
    return pt[0].to_bytes(32, "big") + pt[1].to_bytes(32, "big")


def challenge(Rpt, msg):
    h = hashlib.sha256(b"T-8359:chal:" + msg + pt_bytes(Rpt)).digest()
    return int.from_bytes(h, "big") % R


def main():
    violations = 0
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    g_on = on_curve(G)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    if not (p_prime and r_prime and g_on and rG_O and rm1G_negG):
        violations += 1

    # Vandermonde elimination identity checks modulo R on 16 triples.
    vand_ok = 0
    for i in range(NUM_SIGS):
        r1 = det_scalar(f"T-8359:v:r1:{i}")
        r2 = det_scalar(f"T-8359:v:r2:{i}")
        r3 = det_scalar(f"T-8359:v:r3:{i}")
        e0 = det_scalar(f"T-8359:v:e0:{i}")
        e1 = det_scalar(f"T-8359:v:e1:{i}")
        e2 = det_scalar(f"T-8359:v:e2:{i}")

        def Pval(x):
            return (e0 + x * e1 + x * x * e2) % R

        lhs = ((r2 - r3) * Pval(r1) + (r3 - r1) * Pval(r2) + (r1 - r2) * Pval(r3)) % R
        rhs = (-(r1 - r2) * (r2 - r3) * (r3 - r1) * e2) % R
        if lhs == rhs:
            vand_ok += 1
        else:
            violations += 1

    sigs = []
    for i in range(NUM_SIGS):
        msg = f"T-8359:msg:{i}".encode("ascii")
        x = det_scalar(f"T-8359:x:{i}")
        X = ec_mul(x, G)
        k = det_scalar(f"T-8359:k:{i}")
        Rpt = ec_mul(k, G)
        e = challenge(Rpt, msg)
        s = (k + e * x) % R
        sigs.append((Rpt, s, e, X))

    individual_ok = 0
    for Rpt, s, e, X in sigs:
        lhs = ec_mul(s, G)
        rhs = ec_add_aff(Rpt, ec_mul(e, X))
        if lhs == rhs:
            individual_ok += 1
        else:
            violations += 1

    rho = det_scalar("T-8359:rho")
    weights = [1]
    for _ in range(1, NUM_SIGS):
        weights.append((weights[-1] * rho) % R)
    total_scalar = sum(weights[i] * sigs[i][1] for i in range(NUM_SIGS)) % R
    lhs_batch = ec_mul(total_scalar, G)
    rhs_batch = None
    for i in range(NUM_SIGS):
        Rpt, s, e, X = sigs[i]
        w = weights[i]
        rhs_batch = ec_add_aff(rhs_batch, ec_mul(w, Rpt))
        rhs_batch = ec_add_aff(rhs_batch, ec_mul((w * e) % R, X))
    batch_ok = (lhs_batch == rhs_batch)
    if not batch_ok:
        violations += 1

    weightG = [ec_mul(w, G) for w in weights]
    forged_caught = 0
    for i in range(NUM_SIGS):
        lhs_new = ec_add_aff(lhs_batch, weightG[i])
        if lhs_new != rhs_batch:
            forged_caught += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8359",
        "theorem": "ECDLP.R368.H3",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "vandermonde_identity_checks_ok": vand_ok,
        "signatures": NUM_SIGS,
        "individual_signatures_ok": individual_ok,
        "power_weighted_batch_ok": batch_ok,
        "single_corruptions_caught_ok": forged_caught,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and vand_ok == NUM_SIGS
            and individual_ok == NUM_SIGS
            and batch_ok
            and forged_caught == NUM_SIGS
        ),
    }
    print("T-8359 power-weighted Schnorr batching verifier on NIST P-256: 16 signatures.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
