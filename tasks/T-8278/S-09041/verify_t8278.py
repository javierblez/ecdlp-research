#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8278 (ECDLP.R396J0.H1):
Bowe's BLS12-381 G_1 fast subgroup check [z^2]P + phi(P) = O.

Certifies BLS12-381 (z = -0xd201000000010000, p, r = z^4 - z^2 + 1, h1 = (z-1)^2/3,
E_1: y^2 = x^3 + 4, unreduced [r]G1 = O and [r-1]G1 = -G1, beta^2 + beta + 1 = 0 mod p
with phi(G1) = [-z^2]G1), verifies all H1 identities, and tests Bowe's fast check
[z^2]P + phi(P) == O against:
  - 25 valid G_1 points (all accepted; cross-checked against unreduced [r]P == O),
  - 25 invalid cofactor-contaminated points P_raw = Q_valid + T_cofactor with
    [r]P_raw != O (all rejected; 0 false positives).

Emits flat, timing-free ECDLP_RESULT_JSON. No general o(sqrt(r)) claim.
"""

import hashlib
import json

# Exact BLS12-381 seed and derived parameters
Z = -0xD201000000010000
R = Z ** 4 - Z ** 2 + 1
H1 = ((Z - 1) ** 2) // 3
P = H1 * R + Z
B = 4
Z2 = Z * Z

# Standard BLS12-381 G_1 generator (x = 0x17f1..., y = 0x08b3...)
G1 = (
    0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
    0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1,
)
NUM_VALID = 25
NUM_INVALID = 25


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def ec_neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P)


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


def find_beta_for_neg_z2():
    """Find primitive cube root of unity beta mod P such that phi(G1) = [-z^2]G1."""
    # p = 3 mod 4 for BLS12-381, so sqrt(-3) = (-3)^((p+1)//4) mod p
    assert P % 4 == 3
    s = pow((-3) % P, (P + 1) // 4, P)
    assert (s * s) % P == (-3) % P
    inv2 = (P + 1) // 2
    b1 = ((-1 + s) * inv2) % P
    b2 = ((-1 - s) * inv2) % P
    assert (b1 * b1 + b1 + 1) % P == 0 and (b2 * b2 + b2 + 1) % P == 0
    neg_z2_G = ec_neg(ec_mul_unreduced(Z2, G1))
    if ((b1 * G1[0]) % P, G1[1]) == neg_z2_G:
        return b1, b2
    assert ((b2 * G1[0]) % P, G1[1]) == neg_z2_G
    return b2, b1


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (R - 3))


def find_raw_curve_points(count: int):
    """Find deterministic raw points on E_1(F_p) via p = 3 mod 4 square root."""
    pts = []
    ctr = 1
    while len(pts) < count:
        x = (int.from_bytes(hashlib.sha256(f"T-8278:raw:{ctr}".encode("ascii")).digest(), "big") * 17 + ctr) % P
        ctr += 1
        rhs = (pow(x, 3, P) + B) % P
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs and y != 0:
            pt = (x, y)
            # Confirm point is cofactor-contaminated ([r]pt != O) and has order dividing h1*r
            if ec_mul_unreduced(R, pt) is not None:
                pts.append(pt)
    return pts


def main():
    violations = 0

    # 1. Certify BLS12-381 parameters and H1 algebraic identities
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    h1_int_exact = ((Z - 1) ** 2) % 3 == 0
    h1_id_1 = ((-Z2) ** 2 + (-Z2) + 1) == R
    h1_id_2 = ((Z2 - 1) ** 2 + (Z2 - 1) + 1) == R
    h1_id_3 = (Z2 * Z2 - Z2 + 1) == R
    g1_on = on_curve(G1)
    rG1_O = ec_mul_unreduced(R, G1) is None
    rm1G1_neg = ec_mul_unreduced(R - 1, G1) == ec_neg(G1)
    if not (p_prime and r_prime and h1_int_exact and h1_id_1 and h1_id_2 and h1_id_3 and g1_on and rG1_O and rm1G1_neg):
        violations += 1

    beta, beta_conj = find_beta_for_neg_z2()
    phi = lambda pt: None if pt is None else ((beta * pt[0]) % P, pt[1])
    phi_conj = lambda pt: None if pt is None else ((beta_conj * pt[0]) % P, pt[1])

    # Confirm both eigenvalues on G1
    eig1_ok = ec_add(ec_mul_unreduced(Z2, G1), phi(G1)) is None
    eig2_ok = phi_conj(G1) == ec_mul_unreduced(Z2 - 1, G1)
    if not (eig1_ok and eig2_ok):
        violations += 1

    # 2. Test 25 valid G_1 points: [z^2]P + phi(P) == O AND [r]P == O
    valid_bowe_accept = 0
    valid_r_check_ok = 0
    for idx in range(NUM_VALID):
        k = det_scalar(f"T-8278:valid:{idx}")
        Pt = ec_mul_unreduced(k, G1)
        assert Pt is not None and on_curve(Pt)
        if ec_add(ec_mul_unreduced(Z2, Pt), phi(Pt)) is None:
            valid_bowe_accept += 1
        else:
            violations += 1
        if ec_mul_unreduced(R, Pt) is None:
            valid_r_check_ok += 1
        else:
            violations += 1

    # 3. Test 25 invalid cofactor-contaminated points: [z^2]P + phi(P) != O AND [r]P != O
    #    Also confirm clearing cofactor [h1]P makes Bowe's check pass!
    invalid_pts = find_raw_curve_points(NUM_INVALID)
    invalid_bowe_reject = 0
    invalid_cleared_accept = 0
    for Pt in invalid_pts:
        assert on_curve(Pt)
        if ec_add(ec_mul_unreduced(Z2, Pt), phi(Pt)) is not None:
            invalid_bowe_reject += 1
        else:
            violations += 1
        P_clr = ec_mul_unreduced(H1, Pt)
        if P_clr is not None and ec_add(ec_mul_unreduced(Z2, P_clr), phi(P_clr)) is None:
            invalid_cleared_accept += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8278",
        "theorem": "ECDLP.R396J0.H1",
        "curve": "BLS12-381 G1",
        "z_hex": hex(Z),
        "p_bits": P.bit_length(),
        "r_bits": R.bit_length(),
        "z2_bits": Z2.bit_length(),
        "p_prime": p_prime,
        "r_prime": r_prime,
        "h1_identities_ok": bool(h1_id_1 and h1_id_2 and h1_id_3),
        "g1_on_curve": g1_on,
        "unreduced_rG1_eq_O": rG1_O,
        "unreduced_rm1G1_eq_negG1": rm1G1_neg,
        "eigenvalues_verified": bool(eig1_ok and eig2_ok),
        "valid_tested": NUM_VALID,
        "valid_bowe_accepted": valid_bowe_accept,
        "valid_r_annihilated": valid_r_check_ok,
        "invalid_tested": NUM_INVALID,
        "invalid_bowe_rejected": invalid_bowe_reject,
        "invalid_cleared_bowe_accepted": invalid_cleared_accept,
        "violations": violations,
        "ok": (
            violations == 0
            and valid_bowe_accept == NUM_VALID
            and valid_r_check_ok == NUM_VALID
            and invalid_bowe_reject == NUM_INVALID
            and invalid_cleared_accept == NUM_INVALID
        ),
    }

    print(
        f"T-8278 Bowe BLS12-381 G1 check: valid_accept={valid_bowe_accept}/{NUM_VALID}, "
        f"invalid_reject={invalid_bowe_reject}/{NUM_INVALID}, "
        f"cleared_accept={invalid_cleared_accept}/{NUM_INVALID}, violations={violations}"
    )
    assert out["ok"], "Verification failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
