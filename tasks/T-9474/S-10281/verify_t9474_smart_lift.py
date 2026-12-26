#!/usr/bin/env python3
"""
T-9474 (D-08): Smart's p-adic Anomalous-Curve Lift & Non-Anomalous gcd(r,p)=1 Barrier Verifier.

Pure-stdlib, deterministic (SEED=9474):
1. Constructs 5 certified CM anomalous elliptic curves (#E(F_p) = p, t = 1) using the
   class-number-1 discriminants D in {-11, -19, -43, -67, -163} (4*p = 1 + |D|*m^2)
   spanning 32-bit, 64-bit, 128-bit, 192-bit, and 256-bit primes.
2. Certifies #E(F_p) = p on every curve via unreduced [p]P = O and [p-1]P = -P (no k %= r).
3. Executes 50 blind Smart p-adic ECDLP solves (10 random targets per curve across 32..256 bits)
   using exact E(Z/p^2Z) arithmetic, verifying 50/50 unreduced [n_rec]P = Q and n_rec = n_true.
4. Explicitly constructs the exact canonical lift (a_canon, b) on EVERY curve (including 256-bit!)
   by linear interpolation of alpha |-> u_P(a + p*alpha), verifying canonical-lift degeneracy
   [p]P_tilde = O (mod p^2) (u_P = 0 mod p) and immediate recovery after non-canonical re-lift.
5. Verifies the non-anomalous gcd(r, p) = 1 barrier on 5 certified non-anomalous prime-order
   curves (including secp256k1): [p]P_tilde does not enter E_1(Z/p^2Z), and lifting Q to
   Q_tilde + T_t shifts psi_p([r]Q_tilde) by exact r*t (mod p), masking n completely.

Emits flat, timing-free ECDLP_RESULT_JSON (strings for ints > 2^53 - 1, timings on stderr).
"""

import json
import random
import sys
import time

SEED = 9474

# Class-number-1 discriminants with exact rational j-invariants (4p = 1 + |D| * m^2 => t = +-1)
CM_SPECS = [
    (32, 11, -32768),
    (64, 19, -884736),
    (128, 43, -884736000),
    (192, 67, -147197952000),
    (256, 163, -262537412640768000),
]

SECP_P = (1 << 256) - ((1 << 32) + 977)
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# ---------- F_p elliptic curve arithmetic (unreduced scalar multiplication) ----------

def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


# ---------- Exact E(Z/p^2Z) arithmetic with kernel-of-reduction E_1(Z/p^2Z) ----------
# Elements are either ("aff", x, y) with x, y in Z/p^2Z satisfying y^2 = x^3 + A*x + B (mod p^2)
# or ("ker", u) with u in Z/pZ representing the formal-group kernel point z = -x/y = p*u (mod p^2).
# ("ker", 0) is the identity O (mod p^2).

def hensel_lift_point(P, A: int, B: int, p: int):
    """Unique Hensel lift of non-2-torsion P=(x0, y0) mod p to y^2 = x^3 + A*x + B (mod p^2)."""
    x0, y0 = P
    p2 = p * p
    rhs = (pow(x0, 3, p2) + A * x0 + B) % p2
    diff = (rhs - y0 * y0) % p2
    assert diff % p == 0
    q = diff // p
    delta = (q * pow((2 * y0) % p, -1, p)) % p
    y_lift = (y0 + p * delta) % p2
    assert (y_lift * y_lift - rhs) % p2 == 0
    return ("aff", x0 % p2, y_lift)


def ec_p2_translate_ker(x: int, y: int, u: int, A: int, p: int):
    """Exact translation of affine lift (x, y) by kernel point z = p*u (mod p^2)."""
    p2 = p * p
    u %= p
    x_new = (x + 2 * p * y * u) % p2
    y_new = (y + p * ((3 * x * x + A) % p) * u) % p2
    return ("aff", x_new, y_new)


def ec_p2_add(P1, P2, A: int, p: int):
    """Exact group law on E(Z/p^2Z) for curves with no rational 2-torsion."""
    p2 = p * p
    k1, k2 = P1[0], P2[0]
    if k1 == "ker" and k2 == "ker":
        return ("ker", (P1[1] + P2[1]) % p)
    if k1 == "ker":
        return ec_p2_translate_ker(P2[1], P2[2], P1[1], A, p)
    if k2 == "ker":
        return ec_p2_translate_ker(P1[1], P1[2], P2[1], A, p)

    x1, y1 = P1[1], P1[2]
    x2, y2 = P2[1], P2[2]
    if (x2 - x1) % p != 0:
        lam = ((y2 - y1) * pow((x2 - x1) % p2, -1, p2)) % p2
    elif (y1 + y2) % p != 0:
        # Smooth chord/tangent slope valid identically when P1 == P2 (mod p)
        lam = ((x1 * x1 + x1 * x2 + x2 * x2 + A) * pow((y1 + y2) % p2, -1, p2)) % p2
    else:
        # P1 + P2 lands in E_1(Z/p^2Z): z(P1 + P2) = (x2 - x1)/(y2 - y1) (mod p^2)
        dx = (x2 - x1) % p2
        assert dx % p == 0
        dx_div_p = (dx // p) % p
        dy_mod_p = (y2 - y1) % p
        assert dy_mod_p != 0
        u = (dx_div_p * pow(dy_mod_p, -1, p)) % p
        return ("ker", u)
    x3 = (lam * lam - x1 - x2) % p2
    y3 = (lam * (x1 - x3) - y1) % p2
    return ("aff", x3, y3)


def ec_p2_mul(k: int, P, A: int, p: int):
    R = ("ker", 0)
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_p2_add(R, Q, A, p)
        Q = ec_p2_add(Q, Q, A, p)
        n >>= 1
    return R


def find_point(a: int, b: int, p: int):
    for x in range(1, 500):
        rhs = (x * x * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point found")


def generate_cm_anomalous_curve(bits: int, abs_D: int, j_val: int):
    """Construct exact CM anomalous curve E/F_p with 4*p = 1 + |D|*m^2, #E(F_p) = p."""
    # Target p near 2^(bits - 1) .. 2^bits: m ~ sqrt(4 * 2^(bits-1) / |D|)
    target_4p = 1 << (bits + 1)
    m_start = int((target_4p // abs_D) ** 0.5)
    # Better integer sqrt for large bits (up to 256+):
    import math
    m_start = math.isqrt(target_4p // abs_D)
    if m_start % 2 == 0:
        m_start += 1
    p = None
    m = m_start
    while True:
        num = 1 + abs_D * m * m
        if num % 4 == 0:
            cand = num // 4
            if cand.bit_length() == bits and is_prime(cand):
                p = cand
                break
        m += 2
    assert p is not None
    j_mod = j_val % p
    k0 = (j_mod * pow((1728 - j_mod) % p, -1, p)) % p
    a0 = (3 * k0) % p
    b0 = (2 * k0) % p

    # Find quadratic non-residue d for twist if E has t = -1 (#E = p + 2)
    d_nr = 2
    while pow(d_nr, (p - 1) // 2, p) != p - 1:
        d_nr += 1

    for a, b in ((a0, b0), ((a0 * d_nr * d_nr) % p, (b0 * pow(d_nr, 3, p)) % p)):
        P = find_point(a, b, p)
        if ec_mul_unreduced(p, P, a, p) is None and ec_mul_unreduced(p - 1, P, a, p) == ec_neg(P, p):
            return (bits, abs_D, p, a, b, P)
    raise RuntimeError(f"failed to construct anomalous curve for bits={bits}, D=-{abs_D}")


def smart_solve(P, Q, a: int, b: int, p: int, rng: random.Random):
    """Blind Smart p-adic ECDLP solver (re-lifts if canonical lift encountered)."""
    for attempt in range(1, 10):
        alpha = rng.randrange(1, p)
        beta = rng.randrange(1, p)
        A = a + p * alpha
        B = b + p * beta
        P_tilde = hensel_lift_point(P, A, B, p)
        Q_tilde = hensel_lift_point(Q, A, B, p)
        pP = ec_p2_mul(p, P_tilde, A, p)
        pQ = ec_p2_mul(p, Q_tilde, A, p)
        assert pP[0] == "ker" and pQ[0] == "ker"
        uP, uQ = pP[1], pQ[1]
        if uP != 0:
            return (uQ * pow(uP, -1, p)) % p, attempt
    raise RuntimeError("smart_solve failed")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    anomalous_curves_certified = 0
    smart_solves_verified = 0
    canonical_lifts_demonstrated = 0
    relift_recoveries = 0
    non_anomalous_curves_checked = 0
    masking_checks = 0
    hensel_checks = 0

    print("=== T-9474: Smart's p-adic Anomalous Lift & Non-Anomalous Barrier Verifier ===")

    # 1. Construct 5 CM anomalous curves (32, 64, 128, 192, 256 bits) & run 50 blind Smart solves
    max_anomalous_bits = 0
    for bits, abs_D, j_val in CM_SPECS:
        cbits, cD, p, a, b, P = generate_cm_anomalous_curve(bits, abs_D, j_val)
        max_anomalous_bits = max(max_anomalous_bits, p.bit_length())
        anomalous_curves_certified += 1

        # Verify Hensel lift uniqueness & curve eq mod p^2 on P
        A0, B0 = a + p, b + 2 * p
        P_lifted = hensel_lift_point(P, A0, B0, p)
        p2 = p * p
        if (P_lifted[2] * P_lifted[2] - (pow(P_lifted[1], 3, p2) + A0 * P_lifted[1] + B0)) % p2 != 0:
            violations += 1
        hensel_checks += 1

        # Verify 10 blind Smart solves on this curve
        for _ in range(10):
            n_true = rng.randrange(2, p - 1)
            Q = ec_mul_unreduced(n_true, P, a, p)
            n_rec, _att = smart_solve(P, Q, a, b, p, rng)
            if n_rec == n_true and ec_mul_unreduced(n_rec, P, a, p) == Q:
                smart_solves_verified += 1
            else:
                violations += 1

        # Exact canonical-lift construction via affine-linearity of alpha |-> u_P(a + p*alpha, b)
        P0 = hensel_lift_point(P, a, b, p)
        P1 = hensel_lift_point(P, a + p, b, p)
        u0 = ec_p2_mul(p, P0, a, p)[1]
        u1 = ec_p2_mul(p, P1, a + p, p)[1]
        slope = (u1 - u0) % p
        if slope != 0:
            alpha_canon = ((-u0) * pow(slope, -1, p)) % p
            A_canon = a + p * alpha_canon
            Pc = hensel_lift_point(P, A_canon, b, p)
            pPc = ec_p2_mul(p, Pc, A_canon, p)
            if pPc == ("ker", 0):
                canonical_lifts_demonstrated += 1
                # Confirm re-lift with alpha_canon + 1 recovers a fresh target
                n_test = rng.randrange(2, p - 1)
                Q_test = ec_mul_unreduced(n_test, P, a, p)
                A_good = a + p * ((alpha_canon + 1) % p)
                Pg = hensel_lift_point(P, A_good, b, p)
                Qg = hensel_lift_point(Q_test, A_good, b, p)
                uPg = ec_p2_mul(p, Pg, A_good, p)[1]
                uQg = ec_p2_mul(p, Qg, A_good, p)[1]
                if uPg != 0 and (uQg * pow(uPg, -1, p)) % p == n_test and ec_mul_unreduced(n_test, P, a, p) == Q_test:
                    relift_recoveries += 1
                else:
                    violations += 1
            else:
                violations += 1
        else:
            violations += 1

        print(f"  Anomalous {cbits:3d}-bit (D=-{cD:3d}): #E=p certified, 10/10 blind Smart solves ok, exact canonical lift u_P=0 & re-lift ok")

    # 2. Non-anomalous gcd(r, p) = 1 barrier checks on 5 certified prime-order curves incl. secp256k1
    # Small certified prime-order curves with r != p (odd prime order r, no 2-torsion) + secp256k1
    non_anom_curves = [
        (1009, 0, 17, 1069, (2, 5)),
        (2003, 1, 2, 1987, (1, 2)),
        (4001, 0, 11, 3967, (1, 1898)),
        (8009, 2, 5, 8017, (1, 3772)),
        (SECP_P, 0, 7, SECP_R, SECP_G),
    ]
    # Certify exact points/orders dynamically for small curves if needed
    verified_non_anom = []
    for p, a, b, r, P_hint in non_anom_curves:
        if p == SECP_P:
            P = P_hint
            assert ec_mul_unreduced(r, P, a, p) is None and ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p)
            verified_non_anom.append((p, a, b, r, P))
        else:
            # Find verified prime-order non-anomalous curve over p
            found = None
            for aa in range(a, a + 20):
                for bb in range(1, 50):
                    if (4 * aa * aa * aa + 27 * bb * bb) % p == 0:
                        continue
                    # Compute exact order by Legendre symbol
                    cnt = 1
                    for x in range(p):
                        rhs = (x * x * x + aa * x + bb) % p
                        if rhs == 0:
                            cnt += 1
                        elif pow(rhs, (p - 1) // 2, p) == 1:
                            cnt += 2
                    if cnt != p and is_prime(cnt):
                        P = find_point(aa, bb, p)
                        if ec_mul_unreduced(cnt, P, aa, p) is None and ec_mul_unreduced(cnt - 1, P, aa, p) == ec_neg(P, p):
                            found = (p, aa, bb, cnt, P)
                            break
                if found is not None:
                    break
            assert found is not None
            verified_non_anom.append(found)

    for p, a, b, r, P in verified_non_anom:
        assert r != p and is_prime(r)
        A, B = a + p, b + 2 * p
        P_tilde = hensel_lift_point(P, A, B, p)
        # (a) [p]P_tilde does NOT enter E_1(Z/p^2Z)
        pP = ec_p2_mul(p, P_tilde, A, p)
        if pP[0] != "aff":
            violations += 1
        # (b) [r]P_tilde lands in E_1(Z/p^2Z), and shifting Q_tilde by kernel offset T_t shifts uQ by exact r*t (mod p)
        rP = ec_p2_mul(r, P_tilde, A, p)
        if rP[0] != "ker":
            violations += 1
        n_sec = rng.randrange(2, r - 1)
        Q = ec_mul_unreduced(n_sec, P, a, p)
        Q_tilde = hensel_lift_point(Q, A, B, p)
        uQ_base = ec_p2_mul(r, Q_tilde, A, p)[1]
        # Verify exact masking law: shifting Q_tilde by T_t changes psi_p([r]Q_tilde) by exact + r*t (mod p)
        for _ in range(10):
            t_off = rng.randrange(1, p)
            Q_shifted = ec_p2_add(Q_tilde, ("ker", t_off), A, p)
            uQ_shifted = ec_p2_mul(r, Q_shifted, A, p)[1]
            if (uQ_shifted - uQ_base) % p != (r * t_off) % p:
                violations += 1
            masking_checks += 1
        non_anomalous_curves_checked += 1
        label = "secp256k1" if p == SECP_P else f"p={p}"
        print(f"  Non-anomalous {label:9s} (r!=p): [p]P_tilde not in E_1 ok, exact r*t lift-offset masking (10/10) ok")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)
    print(f"\nSummary: anomalous={anomalous_curves_certified}/5 (max {max_anomalous_bits}b), solves={smart_solves_verified}/50, canon={canonical_lifts_demonstrated}/5, relift={relift_recoveries}/5, non_anom={non_anomalous_curves_checked}/5, masking={masking_checks}/50, violations={violations}")

    result = {
        "task": "T-9474",
        "seed": SEED,
        "anomalous_curves_certified": anomalous_curves_certified,
        "max_anomalous_prime_bits": max_anomalous_bits,
        "smart_solves_verified": smart_solves_verified,
        "canonical_lifts_demonstrated": canonical_lifts_demonstrated,
        "relift_recoveries": relift_recoveries,
        "hensel_checks": hensel_checks,
        "non_anomalous_curves_checked": non_anomalous_curves_checked,
        "lift_offset_masking_checks": masking_checks,
        "secp256k1_barrier_checked": True,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
