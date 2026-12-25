#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8783.

Implements dual-key stealth addressing (Send, WatchOnlyScan, DeriveSpendKey,
SignAndVerify) on exact secp256k1 (y^2 = x^3 + 7) using SHA-256 (hashlib).

Across 50 deterministic random receivers (v, V=vG; s, S=sG) and 100 ephemeral
transactions (2 per receiver):
  (a) 100/100 watch-only detections using strictly (v, S, R) without spend key s,
      producing 100 distinct one-time public keys P_ot;
  (b) 100/100 exact spend-key derivations [d_ot]G == P_ot, 100/100 valid Schnorr
      spending signatures under P_ot, 100/100 tampered-message rejections, and
      100/100 wrong-key (raw s) signature rejections;
  (c) 0/100 false positives when watch-only scanning 100 unrelated transactions.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import hashlib
import json
import random
import sys
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

RECEIVERS = 50
TX_COUNT = 100
UNRELATED_COUNT = 100
SEED = 8783


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, P) + 7)) % P == 0


def aff_neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P)


def aff_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_dbl(X, Y, Z):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % P
    B = Y * Y % P
    C = B * B % P
    D = 2 * ((X + B) * (X + B) - A - C) % P
    E = 3 * A % P
    F = E * E % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = 2 * Y * Z % P
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % P
    U2 = x2 * Z2 % P
    S2 = y2 * Z % P * Z2 % P
    H = (U2 - X) % P
    r = 2 * (S2 - Y) % P
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z)
        return (0, 1, 0)
    HH = H * H % P
    I = 4 * HH % P
    J = H * I % P
    V = X * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y * J) % P
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, P)
    inv2 = inv * inv % P
    inv3 = inv2 * inv % P
    return (X * inv2 % P, Y * inv3 % P)


def unreduced_scalar_mul(k, pt):
    """Exact unreduced MSB-first binary double-and-add; never reduces k."""
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return jac_to_aff((X, Y, Z))


def ser_point(pt):
    if pt is None:
        return b"\x00" * 64
    return pt[0].to_bytes(32, "big") + pt[1].to_bytes(32, "big")


def hash_shared(shared_pt):
    return int.from_bytes(
        hashlib.sha256(b"T8783-STEALTH-ECDH-v1|" + ser_point(shared_pt)).digest(),
        "big",
    ) % N


def send(V, S, r):
    R = unreduced_scalar_mul(r, G)
    shared = unreduced_scalar_mul(r, V)
    t = hash_shared(shared)
    P_ot = aff_add(unreduced_scalar_mul(t, G), S)
    return R, P_ot


def watch_only_scan(v, S, R, P_ot):
    """Watch-only scanner: takes ONLY (v, S, R, P_ot), never spend key s."""
    shared = unreduced_scalar_mul(v, R)
    t = hash_shared(shared)
    P_cand = aff_add(unreduced_scalar_mul(t, G), S)
    return (P_cand == P_ot), t


def derive_spend_key(v, s, R):
    shared = unreduced_scalar_mul(v, R)
    t = hash_shared(shared)
    return (t + s) % N


def schnorr_challenge(R_sig, P_pub, msg):
    data = b"T8783-SCHNORR-v1|" + ser_point(R_sig) + ser_point(P_pub) + b"|" + msg
    return int.from_bytes(hashlib.sha256(data).digest(), "big") % N


def schnorr_sign(d, P_pub, msg, k_nonce):
    R_sig = unreduced_scalar_mul(k_nonce, G)
    e = schnorr_challenge(R_sig, P_pub, msg)
    z = (k_nonce + e * d) % N
    return (R_sig, z)


def schnorr_verify(P_pub, msg, sig):
    R_sig, z = sig
    if P_pub is None or R_sig is None:
        return False
    if not (on_curve(P_pub) and on_curve(R_sig)):
        return False
    if not (0 <= z < N):
        return False
    e = schnorr_challenge(R_sig, P_pub, msg)
    lhs = unreduced_scalar_mul(z, G)
    rhs = aff_add(R_sig, unreduced_scalar_mul(e, P_pub))
    return lhs == rhs


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_probable_prime(P)
    n_prime = is_probable_prime(N)
    g_on = on_curve(G)
    g_order_ok = (
        unreduced_scalar_mul(N, G) is None
        and unreduced_scalar_mul(N - 1, G) == aff_neg(G)
    )
    if not (p_prime and n_prime and g_on and g_order_ok):
        violations += 1

    rng = random.Random(SEED)

    # Generate 50 deterministic receivers: (v, V, s, S)
    receivers = []
    for _ in range(RECEIVERS):
        v = rng.randrange(1, N)
        s = rng.randrange(1, N)
        V = unreduced_scalar_mul(v, G)
        S = unreduced_scalar_mul(s, G)
        if not (on_curve(V) and on_curve(S)):
            violations += 1
        receivers.append((v, V, s, S))

    watch_detect_ok = 0
    spend_key_ok = 0
    schnorr_valid_ok = 0
    schnorr_tamper_reject_ok = 0
    schnorr_wrongkey_reject_ok = 0
    one_time_pubkeys = set()
    tx_records = []

    for tx_idx in range(TX_COUNT):
        rec_idx = tx_idx % RECEIVERS
        v, V, s, S = receivers[rec_idx]
        r = rng.randrange(1, N)
        R, P_ot = send(V, S, r)
        if P_ot is None or not on_curve(P_ot):
            violations += 1
            continue
        one_time_pubkeys.add(P_ot)
        tx_records.append((rec_idx, R, P_ot))

        # (a) Watch-only detection using strictly (v, S, R)
        matched, _ = watch_only_scan(v, S, R, P_ot)
        if matched:
            watch_detect_ok += 1
        else:
            violations += 1

        # (b) One-time private spend key derivation & Schnorr spend verification
        d_ot = derive_spend_key(v, s, R)
        if unreduced_scalar_mul(d_ot, G) == P_ot:
            spend_key_ok += 1
        else:
            violations += 1

        msg = f"T8783-spend-tx-{tx_idx:03d}".encode("ascii")
        k_nonce = rng.randrange(1, N)
        sig = schnorr_sign(d_ot, P_ot, msg, k_nonce)
        if schnorr_verify(P_ot, msg, sig):
            schnorr_valid_ok += 1
        else:
            violations += 1

        if not schnorr_verify(P_ot, msg + b"-tamper", sig):
            schnorr_tamper_reject_ok += 1
        else:
            violations += 1

        sig_wrong = schnorr_sign(s, P_ot, msg, k_nonce)
        if not schnorr_verify(P_ot, msg, sig_wrong):
            schnorr_wrongkey_reject_ok += 1
        else:
            violations += 1

    # (c) 100 unrelated ephemeral transactions scanned by a non-recipient watch-only key
    false_positives = 0
    unrelated_scanned = 0
    for u_idx in range(UNRELATED_COUNT):
        # Pick a receiver strictly distinct from the intended recipient
        intended_idx, R_unrel, P_ot_unrel = tx_records[u_idx]
        other_idx = (intended_idx + 1 + (u_idx % (RECEIVERS - 1))) % RECEIVERS
        v_other, _, _, S_other = receivers[other_idx]
        # Also test 50 fresh unrelated ephemeral keys directly
        if u_idx >= UNRELATED_COUNT // 2:
            r_fresh = rng.randrange(1, N)
            _, V_rand, _, S_rand = receivers[(other_idx + 1) % RECEIVERS]
            R_unrel, P_ot_unrel = send(V_rand, S_rand, r_fresh)
        matched, _ = watch_only_scan(v_other, S_other, R_unrel, P_ot_unrel)
        unrelated_scanned += 1
        if matched:
            false_positives += 1
            violations += 1

    distinct_ot_pubkeys = len(one_time_pubkeys)
    ok = (
        violations == 0
        and p_prime
        and n_prime
        and g_on
        and g_order_ok
        and watch_detect_ok == TX_COUNT
        and spend_key_ok == TX_COUNT
        and schnorr_valid_ok == TX_COUNT
        and schnorr_tamper_reject_ok == TX_COUNT
        and schnorr_wrongkey_reject_ok == TX_COUNT
        and distinct_ot_pubkeys == TX_COUNT
        and unrelated_scanned == UNRELATED_COUNT
        and false_positives == 0
    )

    out = {
        "task": "T-8783",
        "curve": "secp256k1",
        "seed": SEED,
        "receivers": RECEIVERS,
        "transactions": TX_COUNT,
        "unrelated_scanned": unrelated_scanned,
        "p_probable_prime_ok": p_prime,
        "n_probable_prime_ok": n_prime,
        "g_on_curve_ok": g_on,
        "g_order_unreduced_ok": g_order_ok,
        "watch_only_detect_ok": watch_detect_ok,
        "spend_key_dG_eq_Pot_ok": spend_key_ok,
        "schnorr_valid_ok": schnorr_valid_ok,
        "schnorr_tamper_reject_ok": schnorr_tamper_reject_ok,
        "schnorr_wrongkey_reject_ok": schnorr_wrongkey_reject_ok,
        "distinct_one_time_pubkeys": distinct_ot_pubkeys,
        "unrelated_false_positives": false_positives,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8783 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
