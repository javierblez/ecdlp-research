#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8304 (ECDLP.R364.H3):
LSAG special-soundness rewinding and nonce-reuse key extraction.

Over secp256k1 (named curve required by the task; prime order N):
  1. certifies basepoint G on curve, unreduced [N]G = O and [N-1]G = -G;
  2. across 25 deterministic trials, generates a signer key P0 = [x0]G and
     two different rings containing P0 at index 0; signs both rings with the
     SAME deterministic nonce alpha (LSAG nonce reuse) producing transcripts
     (c0, s0) and (c0', s0') with c0 != c0' mod N;
  3. verifies both LSAG signatures, checks both close the G-ring with alpha,
     computes inv = (c0' - c0)^(-1) mod N and recovers
     x_rec = (s0 - s0') * inv mod N;
  4. checks 25/25 exact secret-key recoveries x_rec == x0 and [x_rec]G == P0.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
NUM_TRIALS = 25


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


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (N - 1))


def pt_bytes(pt):
    if pt is None:
        return b"INF"
    return pt[0].to_bytes(32, "big") + pt[1].to_bytes(32, "big")


def challenge(L, Rpt):
    h = hashlib.sha256(b"T-8304:chal:" + pt_bytes(L) + pt_bytes(Rpt)).digest()
    return int.from_bytes(h, "big") % N


def hash_to_point(pt):
    """Deterministic hash-to-curve H_p(P) on secp256k1 (p = 3 mod 4)."""
    base = b"T-8304:Hp:" + pt_bytes(pt)
    ctr = 0
    while True:
        h = hashlib.sha256(base + ctr.to_bytes(4, "big")).digest()
        ctr += 1
        x = int.from_bytes(h[:32], "big") % P
        rhs = (x * x * x + B) % P
        if rhs == 0:
            continue
        if pow(rhs, (P - 1) // 2, P) != 1:
            continue
        y = pow(rhs, (P + 1) // 4, P)
        if y * y % P != rhs:
            continue
        if (h[31] & 1) == 1:
            y = (-y) % P
        return (x, y)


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
        s[i] = det_scalar(f"{label}:s:{i}")
        L[i] = ec_add(ec_mul(s[i], G), ec_mul(c[i], ring[i]))
        Rpts[i] = ec_add(ec_mul(s[i], Hmap[i]), ec_mul(c[i], I))
        c[(i + 1) % n] = challenge(L[i], Rpts[i])
        i = (i + 1) % n
    s[pi] = (alpha - c[pi] * x) % N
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
    g_on = on_curve(G)
    nG_O = ec_mul(N, G) is None
    nm1G_negG = ec_mul(N - 1, G) == ec_neg(G)
    if not (g_on and nG_O and nm1G_negG):
        violations += 1

    sigs_ok = 0
    closure_ok = 0
    extraction_ok = 0
    distinct_challenge_ok = 0

    for trial in range(NUM_TRIALS):
        x0 = det_scalar(f"T-8304:signer:{trial}")
        P0 = ec_mul(x0, G)
        # Different rings sharing P0 at index 0; same nonce alpha reused.
        decoys_a = [ec_mul(det_scalar(f"T-8304:A:{trial}:{j}"), G) for j in range(2)]
        decoys_b = [ec_mul(det_scalar(f"T-8304:B:{trial}:{j}"), G) for j in range(3)]
        ring_a = [P0] + decoys_a
        ring_b = [P0] + decoys_b
        Hmap_a = [hash_to_point(Pk) for Pk in ring_a]
        Hmap_b = [hash_to_point(Pk) for Pk in ring_b]
        H = Hmap_a[0]
        I = ec_mul(x0, H)
        alpha = det_scalar(f"T-8304:alpha:{trial}")
        sig_a = sign_lsag(ring_a, 0, x0, alpha, I, Hmap_a, f"T-8304:a:{trial}")
        sig_b = sign_lsag(ring_b, 0, x0, alpha, I, Hmap_b, f"T-8304:b:{trial}")
        c0, s_a, _ = sig_a
        c0p, s_b, _ = sig_b
        s0 = s_a[0]
        s0p = s_b[0]
        if verify_lsag(ring_a, sig_a, Hmap_a) and verify_lsag(ring_b, sig_b, Hmap_b):
            sigs_ok += 1
        else:
            violations += 1
        # Both close G-ring with shared nonce alpha.
        if (
            ec_mul(s0, G) == ec_add(ec_mul(alpha, G), ec_mul((-c0) % N, P0))
            and ec_mul(s0p, G) == ec_add(ec_mul(alpha, G), ec_mul((-c0p) % N, P0))
        ):
            closure_ok += 1
        else:
            violations += 1
        if c0 != c0p:
            distinct_challenge_ok += 1
        else:
            violations += 1
        inv = pow((c0p - c0) % N, -1, N)
        x_rec = ((s0 - s0p) % N * inv) % N
        if x_rec == x0 and ec_mul(x_rec, G) == P0 and ((c0p - c0) * inv) % N == 1:
            extraction_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8304",
        "theorem": "ECDLP.R364.H3",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "basepoint_on_curve": g_on,
        "basepoint_unreduced_nG_is_O": nG_O,
        "basepoint_unreduced_nm1G_is_negG": nm1G_negG,
        "trials": NUM_TRIALS,
        "signatures_verified_ok": sigs_ok,
        "shared_nonce_closure_ok": closure_ok,
        "distinct_challenges_ok": distinct_challenge_ok,
        "exact_secret_key_extractions_ok": extraction_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and sigs_ok == NUM_TRIALS
            and closure_ok == NUM_TRIALS
            and distinct_challenge_ok == NUM_TRIALS
            and extraction_ok == NUM_TRIALS
        ),
    }
    print("T-8304 LSAG nonce-reuse key extraction verifier on secp256k1: 25 trials.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
