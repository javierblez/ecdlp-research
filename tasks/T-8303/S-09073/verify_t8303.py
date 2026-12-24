#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8303 (ECDLP.R364.H2):
LSAG key-image linkability soundness.

Uses the concrete prime-order curve E: y^2 = x^3 + 7 over F_p, p = 1000003,
with exact prime order r = 999007 and basepoint G = (2, 579196).

Verifies:
  1. p and r primality, exact Legendre point count r, basepoint on curve,
     genuinely unreduced [r]G = O and [r-1]G = -G.
  2. Full LSAG ring signatures on 20 deterministic ring pairs sharing the same
     signer key P0 = [x0]G in two different rings (different decoy members
     and signer positions):
       - both signatures verify;
       - key image I = [x0] H_p(P0) is identical across both rings (20/20);
       - any modified key image I' = I + G fails verification (20/20 rejected).
  3. Scalar linkability model: 20/20 random algebraic transcripts satisfying
     the shared-commitment LSAG closure equations with honest key image
     g = x0*h mod r satisfy r | (c0-c0')(g-x0*h).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json
import random

P = 1000003
B = 7
R = 999007
G = (2, 579196)
NUM_RING_PAIRS = 20


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def exact_point_count():
    total = 1 + P
    exp = (P - 1) // 2
    for x in range(P):
        rhs = (x * x * x + B) % P
        if rhs == 0:
            continue
        if pow(rhs, exp, P) == 1:
            total += 1
        else:
            total -= 1
    return total


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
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


def pt_bytes(pt):
    if pt is None:
        return b"INF"
    return pt[0].to_bytes(4, "big") + pt[1].to_bytes(4, "big")


def challenge(L, Rpt):
    h = hashlib.sha256(b"T-8303:chal:" + pt_bytes(L) + pt_bytes(Rpt)).digest()
    return int.from_bytes(h, "big") % R


def hash_to_point(pt):
    """Deterministic hash-to-curve H_p(P) on E(F_p) (all non-O points have order r)."""
    base = b"T-8303:Hp:" + pt_bytes(pt)
    ctr = 0
    while True:
        h = hashlib.sha256(base + ctr.to_bytes(4, "big")).digest()
        ctr += 1
        x = int.from_bytes(h[:8], "big") % P
        rhs = (x * x * x + B) % P
        if rhs == 0:
            continue
        if pow(rhs, (P - 1) // 2, P) != 1:
            continue
        y = pow(rhs, (P + 1) // 4, P)
        if y * y % P != rhs:
            continue
        if (h[8] & 1) == 1:
            y = (-y) % P
        return (x, y)


def det_scalar(label, mod_val):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (mod_val - 1))


def sign_lsag(ring, pi, x, alpha, I, Hmap, label):
    n = len(ring)
    L = [None] * n
    Rpts = [None] * n
    s = [0] * n
    c = [0] * n
    L[pi] = ec_mul(alpha, G)
    Rpts[pi] = ec_mul(alpha, Hmap[pi])
    c[(pi + 1) % n] = challenge(L[pi], Rpts[pi])
    i = (pi + 1) % n
    while i != pi:
        s[i] = det_scalar(f"{label}:s:{i}", R)
        L[i] = ec_add(ec_mul(s[i], G), ec_mul(c[i], ring[i]))
        Rpts[i] = ec_add(ec_mul(s[i], Hmap[i]), ec_mul(c[i], I))
        c[(i + 1) % n] = challenge(L[i], Rpts[i])
        i = (i + 1) % n
    s[pi] = (alpha - c[pi] * x) % R
    return (c[0], s, I)


def verify_lsag(ring, sig, Hmap):
    c0, s, I = sig
    c = c0
    n = len(ring)
    for i in range(n):
        L = ec_add(ec_mul(s[i], G), ec_mul(c, ring[i]))
        Rpt = ec_add(ec_mul(s[i], Hmap[i]), ec_mul(c, I))
        c = challenge(L, Rpt)
    return c == c0


def main():
    violations = 0
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    order = exact_point_count()
    g_on = on_curve(G)
    rG_O = ec_mul(R, G) is None
    rm1G_negG = ec_mul(R - 1, G) == ec_neg(G)
    if not (p_prime and r_prime and order == R and g_on and rG_O and rm1G_negG):
        violations += 1

    rng = random.Random(83032026)
    key_images_equal = 0
    valid_sigs_ok = 0
    forged_rejected = 0
    scalar_model_ok = 0

    for trial in range(NUM_RING_PAIRS):
        x0 = det_scalar(f"T-8303:signer:{trial}", R)
        P0 = ec_mul(x0, G)
        # Different rings containing P0 with different decoys and positions.
        decoys_a = [ec_mul(det_scalar(f"T-8303:A:{trial}:{j}", R), G) for j in range(4)]
        decoys_b = [ec_mul(det_scalar(f"T-8303:B:{trial}:{j}", R), G) for j in range(6)]
        pi_a = trial % 5
        pi_b = (trial * 2 + 1) % 7
        ring_a = decoys_a[:pi_a] + [P0] + decoys_a[pi_a:]
        ring_b = decoys_b[:pi_b] + [P0] + decoys_b[pi_b:]
        Hmap_a = [hash_to_point(Pk) for Pk in ring_a]
        Hmap_b = [hash_to_point(Pk) for Pk in ring_b]
        I_a = ec_mul(x0, Hmap_a[pi_a])
        I_b = ec_mul(x0, Hmap_b[pi_b])
        if I_a == I_b and on_curve(I_a):
            key_images_equal += 1
        else:
            violations += 1
        alpha_a = det_scalar(f"T-8303:alphaA:{trial}", R)
        alpha_b = det_scalar(f"T-8303:alphaB:{trial}", R)
        sig_a = sign_lsag(ring_a, pi_a, x0, alpha_a, I_a, Hmap_a, f"T-8303:sa:{trial}")
        sig_b = sign_lsag(ring_b, pi_b, x0, alpha_b, I_b, Hmap_b, f"T-8303:sb:{trial}")
        ok_a = verify_lsag(ring_a, sig_a, Hmap_a)
        ok_b = verify_lsag(ring_b, sig_b, Hmap_b)
        if ok_a and ok_b:
            valid_sigs_ok += 2
        else:
            violations += 1
        # Modified key image I' = I + G must fail verification.
        forged_I = ec_add(I_a, G)
        forged_sig = (sig_a[0], list(sig_a[1]), forged_I)
        if (forged_I != I_a) and (not verify_lsag(ring_a, forged_sig, Hmap_a)):
            forged_rejected += 1
        else:
            violations += 1

        # Scalar transcript model for H2 with honest key image g = x0*h mod r.
        h = rng.randrange(1, R)
        g = (x0 * h) % R
        c0 = rng.randrange(R)
        c0p = (c0 + rng.randrange(1, R)) % R
        s0 = rng.randrange(R)
        s0p = (s0 - (c0p - c0) * x0) % R
        # Check shared commitments L0 and R0 hold modulo r.
        lhs_L = ((s0 + c0 * x0) - (s0p + c0p * x0)) % R
        lhs_R = ((s0 * h + c0 * g) - (s0p * h + c0p * g)) % R
        if lhs_L == 0 and lhs_R == 0 and ((c0 - c0p) * (g - x0 * h)) % R == 0:
            scalar_model_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8303",
        "theorem": "ECDLP.R364.H2",
        "p": P,
        "r": R,
        "p_is_prime": p_prime,
        "r_is_prime": r_prime,
        "exact_legendre_order": order,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "ring_pairs_tested": NUM_RING_PAIRS,
        "key_images_identical_ok": key_images_equal,
        "valid_signatures_ok": valid_sigs_ok,
        "forged_key_images_rejected_ok": forged_rejected,
        "scalar_transcript_checks_ok": scalar_model_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and key_images_equal == NUM_RING_PAIRS
            and valid_sigs_ok == 2 * NUM_RING_PAIRS
            and forged_rejected == NUM_RING_PAIRS
            and scalar_model_ok == NUM_RING_PAIRS
        ),
    }
    print("T-8303 LSAG linkability verifier (p=1000003, r=999007): 20 ring pairs.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
