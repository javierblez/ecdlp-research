#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8302 (ECDLP.R364.H1):
Full n = 8-member LSAG elliptic-curve ring signing and verification over
E(F_p): y^2 = x^3 + 7, p = 1000003, exact prime order r = 999007.

Verifies:
  1. p = 1000003 and r = 999007 are prime, G = (2, 579196) lies on E(F_p),
     genuinely unreduced [r]G = O (no k %= r), and [r - 1]G = -G;
  2. Across 20 deterministic signers (covering all ring positions pi in 0..7)
     with fresh 8-member rings:
       - Direct H1 divisibility checks at closing index pi;
       - Full 8-member LSAG ring signing and blind verification (20/20 accept);
       - Cross-ring key-image linkability on a second message/ring (20/20 match);
       - Tamper rejection for modified message, perturbed s_0, and perturbed I
         (20/20 each rejected).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

P = 1000003
B = 7
R = 999007
GX = 2
GY = 579196
RING_SIZE = 8
NUM_SIGNERS = 20


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def on_curve(pt) -> bool:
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
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Unreduced binary double-and-add (NO k %= R)."""
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def hash_to_curve(pt):
    """Deterministic try-and-increment hash-to-curve H_p(P) -> E(F_p) \\ {O}."""
    x_in, y_in = pt
    ctr = 0
    while True:
        h = hashlib.sha256(f"T-8302:Hp:{x_in}:{y_in}:{ctr}".encode("ascii")).digest()
        x = int.from_bytes(h[:8], "big") % P
        rhs = (x * x * x + B) % P
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            if y % 2 == 1:
                y = P - y
            return (x, y)
        ctr += 1


def hash_challenge(msg: bytes, ring, L_pt, R_pt) -> int:
    """Domain-separated ring challenge H_s(m, ring, L, R) in [1, R - 1]."""
    h = hashlib.sha256()
    h.update(b"T-8302:LSAG:Hs:")
    h.update(msg)
    for px, py in ring:
        h.update(f"|{px},{py}".encode("ascii"))
    lx, ly = (0, 0) if L_pt is None else L_pt
    rx, ry = (0, 0) if R_pt is None else R_pt
    h.update(f"|L={lx},{ly}|R={rx},{ry}".encode("ascii"))
    return 1 + (int.from_bytes(h.digest(), "big") % (R - 1))


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (R - 1))


def lsag_sign(msg: bytes, ring, pi: int, x_pi: int, G, seed_tag: str):
    n = len(ring)
    H_ring = [hash_to_curve(pk) for pk in ring]
    I_img = ec_mul_unreduced(x_pi, H_ring[pi])

    alpha = det_scalar(f"{seed_tag}:alpha")
    s_vec = [0] * n
    c_vec = [0] * n

    L_pi = ec_mul_unreduced(alpha, G)
    R_pi = ec_mul_unreduced(alpha, H_ring[pi])
    c_vec[(pi + 1) % n] = hash_challenge(msg, ring, L_pi, R_pi)

    for step in range(1, n):
        i = (pi + step) % n
        s_i = det_scalar(f"{seed_tag}:s:{i}")
        s_vec[i] = s_i
        L_i = ec_add(ec_mul_unreduced(s_i, G), ec_mul_unreduced(c_vec[i], ring[i]))
        R_i = ec_add(ec_mul_unreduced(s_i, H_ring[i]), ec_mul_unreduced(c_vec[i], I_img))
        c_vec[(i + 1) % n] = hash_challenge(msg, ring, L_i, R_i)

    c_pi = c_vec[pi]
    s_pi = (alpha - c_pi * x_pi) % R
    s_vec[pi] = s_pi
    return (c_vec[0], s_vec, I_img), (alpha, c_pi, s_pi, L_pi, R_pi, H_ring[pi])


def lsag_verify(msg: bytes, ring, sig, G) -> bool:
    c0, s_vec, I_img = sig
    n = len(ring)
    if len(s_vec) != n or I_img is None or not on_curve(I_img):
        return False
    if not (1 <= c0 < R):
        return False
    c = c0
    for i in range(n):
        if not (0 <= s_vec[i] < R):
            return False
        H_i = hash_to_curve(ring[i])
        L_i = ec_add(ec_mul_unreduced(s_vec[i], G), ec_mul_unreduced(c, ring[i]))
        R_i = ec_add(ec_mul_unreduced(s_vec[i], H_i), ec_mul_unreduced(c, I_img))
        c = hash_challenge(msg, ring, L_i, R_i)
    return c == c0


def main():
    violations = 0
    G = (GX, GY)
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    g_on = on_curve(G)
    rg_is_o = ec_mul_unreduced(R, G) is None
    rm1g_is_neg_g = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    if not (p_prime and r_prime and g_on and rg_is_o and rm1g_is_neg_g):
        violations += 1

    h1_ok = 0
    verify_ok = 0
    link_ok = 0
    tamper_msg_rej = 0
    tamper_s_rej = 0
    tamper_I_rej = 0

    for idx in range(NUM_SIGNERS):
        pi = idx % RING_SIZE
        x_pi = det_scalar(f"T-8302:signer_sk:{idx}")
        P_pi = ec_mul_unreduced(x_pi, G)

        ring = []
        for j in range(RING_SIZE):
            if j == pi:
                ring.append(P_pi)
            else:
                sk_j = det_scalar(f"T-8302:decoy:{idx}:{j}")
                ring.append(ec_mul_unreduced(sk_j, G))

        msg1 = f"T-8302-lsag-message-A-{idx}".encode("ascii")
        sig1, aux = lsag_sign(msg1, ring, pi, x_pi, G, f"T-8302:sig1:{idx}")
        alpha, c_pi, s_pi, L_pi, R_pi, H_pi = aux

        # 1. Check H1 divisibility relations + exact closing commitment match
        h_test = det_scalar(f"T-8302:h_scalar:{idx}")
        cond_close = (s_pi - (alpha - c_pi * x_pi)) % R == 0
        cond_g = ((s_pi + c_pi * x_pi) - alpha) % R == 0
        cond_h = ((s_pi * h_test + c_pi * (x_pi * h_test)) - alpha * h_test) % R == 0
        L_chk = ec_add(ec_mul_unreduced(s_pi, G), ec_mul_unreduced(c_pi, P_pi))
        R_chk = ec_add(ec_mul_unreduced(s_pi, H_pi), ec_mul_unreduced(c_pi, sig1[2]))
        if cond_close and cond_g and cond_h and L_chk == L_pi and R_chk == R_pi:
            h1_ok += 1
        else:
            violations += 1

        # 2. Blind LSAG verification
        if lsag_verify(msg1, ring, sig1, G):
            verify_ok += 1
        else:
            violations += 1

        # 3. Linkability across a second message and a fresh decoy ring
        pi2 = (pi + 3) % RING_SIZE
        ring2 = []
        for j in range(RING_SIZE):
            if j == pi2:
                ring2.append(P_pi)
            else:
                sk_j = det_scalar(f"T-8302:decoy2:{idx}:{j}")
                ring2.append(ec_mul_unreduced(sk_j, G))
        msg2 = f"T-8302-lsag-message-B-{idx}".encode("ascii")
        sig2, _ = lsag_sign(msg2, ring2, pi2, x_pi, G, f"T-8302:sig2:{idx}")
        if lsag_verify(msg2, ring2, sig2, G) and sig2[2] == sig1[2]:
            link_ok += 1
        else:
            violations += 1

        # 4. Tamper rejection checks
        if not lsag_verify(msg1 + b"-tampered", ring, sig1, G):
            tamper_msg_rej += 1
        else:
            violations += 1

        s_bad = list(sig1[1])
        s_bad[0] = (s_bad[0] + 1) % R
        if not lsag_verify(msg1, ring, (sig1[0], s_bad, sig1[2]), G):
            tamper_s_rej += 1
        else:
            violations += 1

        I_bad = ec_add(sig1[2], G)
        if not lsag_verify(msg1, ring, (sig1[0], sig1[1], I_bad), G):
            tamper_I_rej += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8302",
        "theorem": "ECDLP.R364.H1",
        "p": P,
        "b": B,
        "r": R,
        "p_prime": p_prime,
        "r_prime": r_prime,
        "basepoint_on_curve": g_on,
        "basepoint_unreduced_rG_is_O": rg_is_o,
        "basepoint_rm1G_is_neg_G": rm1g_is_neg_g,
        "ring_size": RING_SIZE,
        "signers_tested": NUM_SIGNERS,
        "h1_closure_checks_ok": h1_ok,
        "lsag_verify_ok": verify_ok,
        "cross_ring_linkability_ok": link_ok,
        "tamper_msg_rejected": tamper_msg_rej,
        "tamper_response_rejected": tamper_s_rej,
        "tamper_key_image_rejected": tamper_I_rej,
        "violations": violations,
        "ok": (
            violations == 0
            and h1_ok == NUM_SIGNERS
            and verify_ok == NUM_SIGNERS
            and link_ok == NUM_SIGNERS
            and tamper_msg_rej == NUM_SIGNERS
            and tamper_s_rej == NUM_SIGNERS
            and tamper_I_rej == NUM_SIGNERS
        ),
    }
    print(
        f"T-8302 LSAG 8-member ring verifier (p={P}, r={R}): "
        f"{verify_ok}/{NUM_SIGNERS} signatures verified, {link_ok}/{NUM_SIGNERS} linked, "
        f"tamper rejections {tamper_msg_rej}/{tamper_s_rej}/{tamper_I_rej}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
