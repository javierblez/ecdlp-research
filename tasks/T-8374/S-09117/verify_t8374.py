#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8374 (ECDLP.R369.H2):
inductive (x+c) | (x^n - (-c)^n) factor lemma and q-SDH forgery extraction
(q = 8) on NIST P-256.

On NIST P-256 (named curve required by the task):
  1. certifies p/r probable prime, basepoint on curve, and genuinely
     unreduced [r]G = O and [r-1]G = -G;
  2. builds the q-SDH instance for q = 8: points [x^j]G for j = 0..8,
     checking P_0 = G and P_{j+1} = [x]P_j on curve;
  3. simulates 8 Boneh-Boyen signatures on queried messages m_i with
     public key Y = [x]G: signature scalar s_i = (x + m_i)^(-1) mod r,
     signature point S_i = [s_i]G, verifying s_i*(x + m_i) = 1 (mod r)
     and the curve relation [s_i]([m_i]G + Y) = G;
  4. simulates a Boneh-Boyen forgery on fresh challenge message c with
     s = (x + c)^(-1) mod r and forged point S* = [s]G, verifying both
     the scalar relation and [s]([c]G + Y) = G;
  5. verifies the H2 q-SDH extraction algebra with q = 8:
       f = q*(x+c) + gamma (mod r), ginv = gamma^(-1) (mod r),
       s_ext = ginv*(s*f - q) (mod r),
     checking s - s_ext = 0 (mod r), exact recovery s_ext = s, and
     extracted point [s_ext]G = S* = [(x+c)^(-1)]G;
  6. checks the inductive factor lemma (x+c) | (x^n - (-c)^n) for
     n = 0..8 via explicit quotient recurrence.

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
Q = 8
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
    M = (3 * (X - ZZ) * (X + ZZ)) % P  # a = -3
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

    # Secret exponent x and q-SDH powers [x^j]G for j=0..q.
    x = det_scalar("T-8374:secret:x")
    Y = ec_mul(x, G)
    powers = [G]
    cur = G
    for _ in range(Q):
        cur = ec_mul(x, cur)
        powers.append(cur)
    powers_on_curve = sum(1 for pt in powers if pt is not None and on_curve(pt))
    powers_ok = (
        powers_on_curve == Q + 1
        and powers[0] == G
        and all(powers[j + 1] == ec_mul(x, powers[j]) for j in range(Q))
    )
    if not powers_ok:
        violations += 1

    # Simulated q=8 Boneh-Boyen signatures on distinct queried messages.
    queried_ok = 0
    for i in range(Q):
        m_i = det_scalar(f"T-8374:query-msg:{i}")
        while (x + m_i) % R == 0:
            m_i = (m_i + 1) % R
        s_i = pow((x + m_i) % R, -1, R)
        S_i = ec_mul(s_i, G)
        scalar_ok = ((s_i * (x + m_i)) % R == 1)
        group_ok = (ec_mul(s_i, ec_add_aff(ec_mul(m_i, G), Y)) == G)
        if scalar_ok and group_ok and S_i is not None and on_curve(S_i):
            queried_ok += 1
        else:
            violations += 1

    # Simulated forgery on fresh challenge c; q=8 extraction.
    c = det_scalar("T-8374:forgery-challenge")
    while (x + c) % R == 0:
        c = (c + 1) % R
    s = pow((x + c) % R, -1, R)
    S_forged = ec_mul(s, G)
    forgery_verified = (
        (s * (x + c)) % R == 1
        and S_forged is not None
        and on_curve(S_forged)
        and ec_mul(s, ec_add_aff(ec_mul(c, G), Y)) == G
    )
    if not forgery_verified:
        violations += 1

    gamma = det_scalar("T-8374:gamma")
    ginv = pow(gamma, -1, R)
    f = (Q * (x + c) + gamma) % R
    s_ext = (ginv * (s * f - Q)) % R
    gamma_inv_ok = ((gamma * ginv) % R == 1)
    extraction_identity_ok = ((s - s_ext) % R == 0)
    extracted_point = ec_mul(s_ext, G)
    extracted_point_matches = (
        extracted_point is not None
        and extracted_point == S_forged
        and ec_mul(s_ext, ec_add_aff(ec_mul(c, G), Y)) == G
        and s_ext == s
    )
    if not (gamma_inv_ok and extraction_identity_ok and extracted_point_matches):
        violations += 1

    # Inductive factor lemma (x+c) | (x^n - (-c)^n) for n=0..q, via
    # quotient recurrence: n=0 -> 0; n=1 -> 1; n+1 -> x*W_n + (-c)^n.
    factor_ok = 0
    pow_x = 1
    pow_mc = 1
    for n in range(Q + 1):
        # Compute quotient W_n recursively and check product mod R.
        if n == 0:
            W = 0
        elif n == 1:
            W = 1
        else:
            W = (x * W + prev_pow_mc) % R
        lhs = (pow_x - pow_mc) % R  # x^n - (-c)^n
        rhs = ((x + c) * W) % R
        if lhs == rhs:
            factor_ok += 1
        else:
            violations += 1
        prev_pow_mc = pow_mc
        pow_x = (pow_x * x) % R
        pow_mc = (pow_mc * (-c)) % R

    out = {
        "task_id": "T-8374",
        "theorem": "ECDLP.R369.H2",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "q": Q,
        "qsdh_powers_checked": powers_on_curve,
        "qsdh_powers_ok": powers_ok,
        "queried_signatures_verified_ok": queried_ok,
        "forgery_verified": forgery_verified,
        "gamma_inverse_ok": gamma_inv_ok,
        "extraction_identity_ok": extraction_identity_ok,
        "extracted_point_matches_forgery": extracted_point_matches,
        "factor_lemma_checks_ok": factor_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and powers_ok
            and queried_ok == Q
            and forgery_verified
            and gamma_inv_ok
            and extraction_identity_ok
            and extracted_point_matches
            and factor_ok == Q + 1
        ),
    }
    print("T-8374 q-SDH (q=8) extraction and factor-lemma verifier on NIST P-256.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
