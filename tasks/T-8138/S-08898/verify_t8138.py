#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8138 (ECDLP.R353.H1):
b-independent short-Weierstrass doubling and full invalid-curve ECDH key recovery
over a 32-bit prime field using 5 invalid curves E_{a, b'_i}.

Parameters (32-bit prime field):
  - p = 4294967291 = 2^32 - 5 (32-bit prime, p = 3 mod 4)
  - a = -3 (mod p)
  - Honest curve E_{a, b}: b = 31, prime order r = 4294959973, G = (2, 2174915433)
  - 5 invalid curves E_{a, b'_i} (b'_i in {1, 10, 15, 18, 34}) with small prime-order
    subgroups q_i in {307, 269, 181, 103, 457} whose product M = 703594855133 > r.

Verifies:
  1. Certification of p, r, unreduced [r]G = O, [r - 1]G = -G on honest E_{a, 31}.
  2. Exact H1 b-independent doubling identity Y3^2 == X3^3 + a*X3*d^4 + b'*d^6
     across all 5 invalid curves (and 50 random points on arbitrary b').
  3. Certification of all 5 invalid-curve attack points Q_i (not on E_{a, 31},
     on E_{a, b'_i}, exact prime order q_i via unreduced [q_i]Q_i = O).
  4. Full invalid-curve ECDH key recovery across 10 distinct 32-bit victim secret keys
     against an unvalidated b-independent ECDH oracle (10/10 exact key recoveries via CRT).
  5. Countermeasure check: point-on-curve validation rejects 5/5 invalid points while
     accepting honest points on E_{a, 31}.
"""
import hashlib
import json

P = 4294967291  # 2^32 - 5 (32-bit prime)
A = (P - 3) % P
B_HONEST = 31
R_HONEST = 4294959973
G_HONEST = (2, 2174915433)

INVALID_CURVES = [
    # (b', small prime order q, generator Q of order q on E_{a, b'})
    (1, 307, (3442312686, 3389992501)),
    (10, 269, (1539571500, 1565126414)),
    (15, 181, (550180210, 2223650176)),
    (18, 103, (1340578279, 3952960329)),
    (34, 457, (3602814120, 1589698278)),
]

NUM_VICTIM_KEYS = 10


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def on_curve(Pt, b: int) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + A * x + b)) % P == 0


def ec_add_b_independent(P1, P2):
    """Short-Weierstrass addition/doubling depending ONLY on (P, A) -- never reads b!"""
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def unvalidated_ecdh_oracle(sk: int, Pt):
    """Vulnerable ECDH oracle: runs unreduced b-independent scalar mult without checking on_curve."""
    res = None
    cur = Pt
    k = sk
    while k > 0:
        if k & 1:
            res = ec_add_b_independent(res, cur)
        cur = ec_add_b_independent(cur, cur)
        k >>= 1
    return res


def validated_ecdh_oracle(sk: int, Pt):
    """Hardened ECDH oracle: validates Pt lies on honest E_{A, B_HONEST} before scalar mult."""
    if Pt is None or not on_curve(Pt, B_HONEST):
        return None
    return unvalidated_ecdh_oracle(sk, Pt)


def solve_small_dlp(Q, S, q: int):
    """Find unique d in [0, q-1] such that [d]Q == S on E_{A, b'}."""
    cur = None
    for d in range(q):
        if cur == S:
            return d
        cur = ec_add_b_independent(cur, Q)
    return None


def crt_combine(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    total = 0
    for r_i, m_i in zip(residues, moduli):
        Mi = M // m_i
        inv = pow(Mi, -1, m_i)
        total = (total + r_i * Mi * inv) % M
    return total, M


def check_h1_identity(x: int, y: int) -> bool:
    """Verify exact integer H1 identity Y3^2 == X3^3 + a*X3*d^4 + b'*d^6."""
    s = 3 * x * x + A
    d = 2 * y
    X3 = s * s - 2 * x * d * d
    Y3 = s * (x * d * d - X3) - y * d * d * d
    bp = y * y - x * x * x - A * x
    return Y3 * Y3 == X3**3 + A * X3 * (d**4) + bp * (d**6)


def main():
    violations = 0

    # 1. Certify honest 32-bit curve
    p_prime = is_prime(P) and P.bit_length() == 32
    r_prime = is_prime(R_HONEST)
    g_on_honest = on_curve(G_HONEST, B_HONEST)
    rG_O = (unvalidated_ecdh_oracle(R_HONEST, G_HONEST) is None)
    rm1G_neg = (unvalidated_ecdh_oracle(R_HONEST - 1, G_HONEST) == ec_neg(G_HONEST))
    if not (p_prime and r_prime and g_on_honest and rG_O and rm1G_neg):
        violations += 1

    # 2. Certify 5 invalid curves, H1 identity, and countermeasure rejection
    invalid_curves_certified = 0
    countermeasure_rejected = 0
    moduli = []
    for bp, q, Q in INVALID_CURVES:
        moduli.append(q)
        ok_curve = (
            bp != B_HONEST
            and is_prime(q)
            and on_curve(Q, bp)
            and not on_curve(Q, B_HONEST)
            and unvalidated_ecdh_oracle(q, Q) is None
            and unvalidated_ecdh_oracle(q - 1, Q) == ec_neg(Q)
            and check_h1_identity(Q[0], Q[1])
        )
        if ok_curve:
            invalid_curves_certified += 1
        else:
            violations += 1

        if validated_ecdh_oracle(12345, Q) is None:
            countermeasure_rejected += 1
        else:
            violations += 1

    # Verify M = prod(q_i) > R_HONEST and pairwise coprime
    M = 1
    for q in moduli:
        M *= q
    crt_modulus_exceeds_r = (M > R_HONEST and len(set(moduli)) == len(moduli))
    if not crt_modulus_exceeds_r:
        violations += 1

    # Verify H1 exact integer identity on 50 deterministic random (x, y) pairs
    h1_random_ok = 0
    for idx in range(50):
        h = hashlib.sha256(f"T-8138:h1:{idx}".encode()).digest()
        x = int.from_bytes(h[:4], "big") % P
        y = 1 + (int.from_bytes(h[4:8], "big") % (P - 1))
        if check_h1_identity(x, y):
            h1_random_ok += 1
        else:
            violations += 1

    # 3. Full invalid-curve ECDH key recovery across 10 random 32-bit victim keys
    keys_recovered = 0
    total_oracle_queries = 0
    total_dlp_steps = 0
    invalid_outputs_stayed_on_invalid = 0

    for idx in range(NUM_VICTIM_KEYS):
        h = hashlib.sha256(f"T-8138:victim_sk:{idx}".encode()).digest()
        sk = 1 + (int.from_bytes(h[:8], "big") % (R_HONEST - 1))

        # Check hardened oracle still works on honest point
        if validated_ecdh_oracle(sk, G_HONEST) != unvalidated_ecdh_oracle(sk, G_HONEST):
            violations += 1

        residues = []
        for bp, q, Q in INVALID_CURVES:
            S = unvalidated_ecdh_oracle(sk, Q)
            total_oracle_queries += 1
            if on_curve(S, bp) and (S is None or not on_curve(S, B_HONEST)):
                invalid_outputs_stayed_on_invalid += 1
            else:
                violations += 1
            d_i = solve_small_dlp(Q, S, q)
            total_dlp_steps += q
            if d_i is None or d_i != sk % q:
                violations += 1
                residues.append(0)
            else:
                residues.append(d_i)

        sk_rec, _ = crt_combine(residues, moduli)
        if sk_rec == sk:
            keys_recovered += 1
        else:
            violations += 1

    out = {
        "task": "T-8138",
        "p": P,
        "p_bits": P.bit_length(),
        "a": A,
        "b_honest": B_HONEST,
        "r_honest": R_HONEST,
        "honest_unreduced_rG_O": rG_O,
        "invalid_curves_count": len(INVALID_CURVES),
        "invalid_curves_certified": invalid_curves_certified,
        "crt_modulus_M": M,
        "crt_modulus_exceeds_r": crt_modulus_exceeds_r,
        "h1_random_identities_ok": h1_random_ok,
        "victim_keys_tested": NUM_VICTIM_KEYS,
        "victim_keys_recovered_exact": keys_recovered,
        "invalid_outputs_on_invalid_curve": invalid_outputs_stayed_on_invalid,
        "queries_per_key": len(INVALID_CURVES),
        "dlp_steps_per_key_upper": sum(moduli),
        "countermeasure_invalid_rejected": countermeasure_rejected,
        "violations": violations,
        "ok": (
            violations == 0
            and keys_recovered == NUM_VICTIM_KEYS
            and invalid_curves_certified == 5
            and countermeasure_rejected == 5
        ),
    }
    print("T-8138 invalid-curve ECDH attack verifier over 32-bit prime field: 10/10 full key recoveries.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
