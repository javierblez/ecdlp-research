#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8375 (ECDLP.R369.H3):
elliptic-curve chameleon-hash trapdoor collisions and collision-to-ECDLP key
extraction on NIST P-256.

On NIST P-256 (named curve required by the task):
  1. certifies p/r probable prime, basepoint on curve, and genuinely
     unreduced [r]G = O and [r-1]G = -G;
  2. across 30 deterministic trials with secret x in [1,r-1] and public key
     Y = [x]G:
       - picks deterministic m1 != m2 and opening t1;
       - computes the trapdoor collision opening
         t2' = t1 + (m1 - m2) * x^(-1) (mod r);
       - verifies the scalar chameleon hash collision
         m1 + t1*x = m2 + t2'*x (mod r);
       - verifies the elliptic-curve hash point collision
         [m1]G + [t1]Y = [m2]G + [t2']Y;
       - verifies the collision is nontrivial (m1 != m2 and t2' != t1);
       - recovers the secret from the collision via
         x_rec = (m1 - m2) * (t2' - t1)^(-1) (mod r),
         checks x_rec == x and [x_rec]G == Y (30/30 ECDLP key recoveries);
       - checks the nontrivial-collision hash equality modulo r.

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
NUM_TRIALS = 30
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


def main():
    violations = 0
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    g_on = on_curve(G)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    if not (p_prime and r_prime and g_on and rG_O and rm1G_negG):
        violations += 1

    trapdoor_collisions_ok = 0
    scalar_hash_eq_ok = 0
    point_hash_eq_ok = 0
    nontrivial_collisions_ok = 0
    key_recoveries_ok = 0
    recovered_pk_match_ok = 0

    for trial in range(NUM_TRIALS):
        x = det_scalar(f"T-8375:x:{trial}")
        xinv = pow(x, -1, R)
        Y = ec_mul(x, G)
        m1 = det_scalar(f"T-8375:m1:{trial}")
        m2 = det_scalar(f"T-8375:m2:{trial}")
        while m2 == m1:
            m2 = (m2 + 1) % R
        t1 = det_scalar(f"T-8375:t1:{trial}")

        # Trapdoor collision finding.
        t2p = (t1 + (m1 - m2) * xinv) % R
        h1 = (m1 + t1 * x) % R
        h2 = (m2 + t2p * x) % R
        if h1 == h2 and (m1 != m2) and (t2p != t1):
            trapdoor_collisions_ok += 1
        else:
            violations += 1
        if h1 == h2:
            scalar_hash_eq_ok += 1
        else:
            violations += 1

        # Elliptic-curve hash H(m,t) = [m]G + [t]Y collision.
        H1_pt = ec_add_aff(ec_mul(m1, G), ec_mul(t1, Y))
        H2_pt = ec_add_aff(ec_mul(m2, G), ec_mul(t2p, Y))
        if H1_pt is not None and H1_pt == H2_pt and on_curve(H1_pt):
            point_hash_eq_ok += 1
        else:
            violations += 1
        # Also verify H1_pt = [h1]G (public hash scalar).
        if H1_pt != ec_mul(h1, G):
            violations += 1

        if m1 != m2 and t2p != t1:
            nontrivial_collisions_ok += 1
        else:
            violations += 1

        # Collision-to-ECDLP key recovery:
        # x = (m1 - m2) * (t2' - t1)^(-1) mod r.
        inv = pow((t2p - t1) % R, -1, R)
        x_rec = ((m1 - m2) % R * inv) % R
        if x_rec == x and ((t2p - t1) * inv) % R == 1:
            key_recoveries_ok += 1
        else:
            violations += 1
        if ec_mul(x_rec, G) == Y and on_curve(Y):
            recovered_pk_match_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8375",
        "theorem": "ECDLP.R369.H3",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "trials": NUM_TRIALS,
        "trapdoor_collisions_ok": trapdoor_collisions_ok,
        "scalar_hash_collisions_ok": scalar_hash_eq_ok,
        "ec_point_hash_collisions_ok": point_hash_eq_ok,
        "nontrivial_collisions_ok": nontrivial_collisions_ok,
        "ecdlp_key_recoveries_ok": key_recoveries_ok,
        "recovered_public_key_matches_ok": recovered_pk_match_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and trapdoor_collisions_ok == NUM_TRIALS
            and scalar_hash_eq_ok == NUM_TRIALS
            and point_hash_eq_ok == NUM_TRIALS
            and nontrivial_collisions_ok == NUM_TRIALS
            and key_recoveries_ok == NUM_TRIALS
            and recovered_pk_match_ok == NUM_TRIALS
        ),
    }
    print("T-8375 chameleon-hash collision and ECDLP key-recovery verifier on NIST P-256: 30 trials.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
