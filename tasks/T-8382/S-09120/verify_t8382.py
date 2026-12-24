#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8382 (ECDLP.R370.H2):
Feldman VSS 3-of-5 commitment verification and threshold public-key
reconstruction on NIST P-256.

On NIST P-256 (named curve required by the task):
  1. certifies p/r probable prime, basepoint on curve, and genuinely
     unreduced [r]G = O, [r-1]G = -G;
  2. creates a degree-2 Feldman VSS sharing a0 + a1*x + a2*x^2 mod r with
     commitments C0=[a0]G, C1=[a1]G, C2=[a2]G and 5 shares y_i = f(i),
     i = 1..5;
  3. verifies every share against commitments:
       [y_i]G = C0 + [i]C1 + [i^2]C2  (5/5);
  4. for all C(5,3) = 10 triples of shares, computes the cleared Lagrange
     weights L1,L2,L3, D, inv=D^(-1) mod r, verifies the H2 modular identity
       (L1*y1 + L2*y2 + L3*y3)*inv = a0 (mod r)
     and exact threshold public-key reconstruction [a0_rec]G = C0 = [a0]G;
  5. corrupts each share individually (y_i -> y_i+1 mod r) and confirms the
     Feldman commitment check fails for every single corruption (5/5).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import itertools
import json

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
N_SHARES = 5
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
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def ec_mul_unreduced(k, pt):
    # Affine double-and-add never reduces k modulo R.
    return ec_mul(k, pt)


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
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

    a0 = 1 + det_scalar("T-8382:a0")
    a1 = 1 + det_scalar("T-8382:a1")
    a2 = 1 + det_scalar("T-8382:a2")
    C0 = ec_mul(a0, G)
    C1 = ec_mul(a1, G)
    C2 = ec_mul(a2, G)
    commitments_ok = all(pt is not None and on_curve(pt) for pt in (C0, C1, C2))
    if not commitments_ok:
        violations += 1

    xs = list(range(1, N_SHARES + 1))
    shares = [(a0 + a1 * x + a2 * x * x) % R for x in xs]

    share_checks_ok = 0
    for x, y in zip(xs, shares):
        lhs = ec_mul(y, G)
        rhs = ec_add(C0, ec_add(ec_mul(x, C1), ec_mul(x * x, C2)))
        if lhs == rhs and on_curve(lhs):
            share_checks_ok += 1
        else:
            violations += 1

    tampered_rejected_ok = 0
    for idx, (x, y) in enumerate(zip(xs, shares)):
        y_bad = (y + 1) % R
        lhs = ec_mul(y_bad, G)
        rhs = ec_add(C0, ec_add(ec_mul(x, C1), ec_mul(x * x, C2)))
        if lhs != rhs:
            tampered_rejected_ok += 1
        else:
            violations += 1

    subsets = list(itertools.combinations(range(N_SHARES), 3))
    h2_identity_ok = 0
    pk_reconstruction_ok = 0
    a0_recovery_ok = 0
    for i1, i2, i3 in subsets:
        x1, x2, x3 = xs[i1], xs[i2], xs[i3]
        y1, y2, y3 = shares[i1], shares[i2], shares[i3]
        L1 = (x2 * x3 * (x3 - x2)) % R
        L2 = (x3 * x1 * (x1 - x3)) % R
        L3 = (x1 * x2 * (x2 - x1)) % R
        D = ((x2 - x1) * (x3 - x1) * (x3 - x2)) % R
        if D == 0:
            violations += 1
            continue
        inv = pow(D, -1, R)
        a0_rec = ((L1 * y1 + L2 * y2 + L3 * y3) * inv) % R
        if (L1 * y1 + L2 * y2 + L3 * y3) * inv % R == a0:
            h2_identity_ok += 1
        else:
            violations += 1
        if a0_rec == a0:
            a0_recovery_ok += 1
        else:
            violations += 1
        if ec_mul(a0_rec, G) == C0 and ec_mul(a0, G) == C0:
            pk_reconstruction_ok += 1
        else:
            violations += 1

    total = len(subsets)
    out = {
        "task_id": "T-8382",
        "theorem": "ECDLP.R370.H2",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "commitments_on_curve_ok": commitments_ok,
        "shares": N_SHARES,
        "threshold": 3,
        "feldman_share_checks_ok": share_checks_ok,
        "tampered_shares_rejected_ok": tampered_rejected_ok,
        "subsets_tested": total,
        "h2_modular_identity_ok": h2_identity_ok,
        "secret_recovery_a0_ok": a0_recovery_ok,
        "threshold_public_key_reconstruction_ok": pk_reconstruction_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and commitments_ok
            and share_checks_ok == N_SHARES
            and tampered_rejected_ok == N_SHARES
            and total == 10
            and h2_identity_ok == total
            and a0_recovery_ok == total
            and pk_reconstruction_ok == total
        ),
    }
    print("T-8382 Feldman VSS 3-of-5 verifier on NIST P-256: share checks and 10 threshold reconstructions.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
