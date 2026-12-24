#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7983 (BIP-32 additive homomorphism & Schnorr adaptor signatures on secp256k1).

Verifies on live secp256k1 (y^2 = x^3 + 7, inline parameters, Jacobian 3M+4S/8M+3S arithmetic):
  1. BIP-32 arbitrary-depth (depths 1..10) additive chain homomorphism:
     derivePub(P0, tweaks) == [deriveKey(d0, tweaks)]G across 20 deterministic HD chains.
  2. Single-hop and multi-hop (depths 1..10) non-hardened root-key compromise:
     d0_rec = (d_leaf - sum(tweaks)) mod r recovers exact root key d0 in 20/20 chains.
  3. Schnorr adaptor signatures (20 trials):
     - pre-signature [s']G == R + [e]P and [s']G + T == (R + T) + [e]P
     - completed signature [s]G == (R + T) + [e]P
     - exact witness extraction t_rec = (s - s') mod r == t and [t_rec]G == T.
  4. Two-party cross-chain atomic swap witness transfer (10 trials):
     extracting t = (sA - sA') mod r from Party A's completed signature adapts Party B's
     pre-signature sB' into a valid Schnorr signature on (RB + T) + [eB]PB.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json

# Exact secp256k1 parameters (SEC 2)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
JAC_INF = (1, 1, 0)


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def jac_dbl(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return JAC_INF
    A = (X * X) % P
    B = (Y * Y) % P
    C = (B * B) % P
    D = (2 * (((X + B) * (X + B) - A - C) % P)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_madd(J1, pt2):
    if pt2 is None:
        return J1
    X1, Y1, Z1 = J1
    x2, y2 = pt2
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        return jac_dbl(J1) if r == 0 else JAC_INF
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z == 0:
        return None
    zinv = pow(Z, -1, P)
    z2 = (zinv * zinv) % P
    z3 = (z2 * zinv) % P
    return ((X * z2) % P, (Y * z3) % P)


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    return jac_to_aff(jac_madd((P1[0], P1[1], 1), P2))


def ec_mul(k, pt):
    k %= R
    if k == 0 or pt is None:
        return None
    acc = JAC_INF
    for bit in bin(k)[2:]:
        if acc[2] != 0:
            acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_madd(acc, pt)
    return jac_to_aff(acc)


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (R - 2)) + 1


def schnorr_challenge(R_pt, P_pt, msg):
    h = hashlib.sha256(
        R_pt[0].to_bytes(32, "big")
        + P_pt[0].to_bytes(32, "big")
        + msg.encode("ascii")
    ).digest()
    c = int.from_bytes(h, "big") % R
    return c if c != 0 else 1


def main():
    violations = 0
    assert on_curve(G) and ec_mul(R - 1, G) == (G[0], (-G[1]) % P)

    # 1 & 2. BIP-32 chain homomorphism + single-hop & multi-hop non-hardened compromise
    bip32_chains = 20
    bip32_hom_checks = 0
    single_hop_rec_checks = 0
    multihop_rec_checks = 0
    total_hops_verified = 0

    for i in range(bip32_chains):
        depth = (i % 10) + 1  # depths 1..10
        d0 = det_scalar(f"T-7983:bip32:root:{i}")
        P0 = ec_mul(d0, G)
        tweaks = [det_scalar(f"T-7983:bip32:chain:{i}:hop:{h}") for h in range(depth)]

        # Step-by-step private and public derivation
        d_cur = d0
        P_cur = P0
        for t in tweaks:
            d_next = (d_cur + t) % R
            P_next = ec_add(P_cur, ec_mul(t, G))
            # Single-hop parent recovery check
            if (d_next - t) % R == d_cur:
                single_hop_rec_checks += 1
            else:
                violations += 1
            d_cur = d_next
            P_cur = P_next
            total_hops_verified += 1

        # Verify chain homomorphism P_leaf == [d_leaf]G == [d0 + sum(tweaks)]G
        d_sum = (d0 + sum(tweaks)) % R
        if P_cur == ec_mul(d_cur, G) and d_cur == d_sum and on_curve(P_cur):
            bip32_hom_checks += 1
        else:
            violations += 1

        # Multi-hop non-hardened compromise: recover root key d0 from d_leaf and public tweaks
        d0_recovered = (d_cur - sum(tweaks)) % R
        if d0_recovered == d0 and ec_mul(d0_recovered, G) == P0:
            multihop_rec_checks += 1
        else:
            violations += 1

    # 3. Schnorr adaptor signature completeness, adaptation, and witness extraction (20 trials)
    adaptor_trials = 20
    adaptor_checks = 0
    for i in range(adaptor_trials):
        d = det_scalar(f"T-7983:adaptor:d:{i}")
        k = det_scalar(f"T-7983:adaptor:k:{i}")
        t = det_scalar(f"T-7983:adaptor:t:{i}")
        P_pub = ec_mul(d, G)
        R_pt = ec_mul(k, G)
        T_pt = ec_mul(t, G)
        R_plus_T = ec_add(R_pt, T_pt)
        e = schnorr_challenge(R_plus_T, P_pub, f"adaptor-msg-{i}")

        s_pre = (k + e * d) % R
        s_comp = (s_pre + t) % R

        pre_ok = ec_mul(s_pre, G) == ec_add(R_pt, ec_mul(e, P_pub))
        pre_adapt_ok = ec_add(ec_mul(s_pre, G), T_pt) == ec_add(R_plus_T, ec_mul(e, P_pub))
        comp_ok = ec_mul(s_comp, G) == ec_add(R_plus_T, ec_mul(e, P_pub))
        t_rec = (s_comp - s_pre) % R
        extract_ok = (t_rec == t) and (ec_mul(t_rec, G) == T_pt)

        if pre_ok and pre_adapt_ok and comp_ok and extract_ok:
            adaptor_checks += 1
        else:
            violations += 1

    # 4. Two-party cross-chain atomic swap witness transfer (10 trials)
    swap_trials = 10
    swap_checks = 0
    for i in range(swap_trials):
        dA = det_scalar(f"T-7983:swap:dA:{i}")
        dB = det_scalar(f"T-7983:swap:dB:{i}")
        kA = det_scalar(f"T-7983:swap:kA:{i}")
        kB = det_scalar(f"T-7983:swap:kB:{i}")
        t_shared = det_scalar(f"T-7983:swap:t:{i}")
        PA, PB = ec_mul(dA, G), ec_mul(dB, G)
        RA, RB = ec_mul(kA, G), ec_mul(kB, G)
        T_pt = ec_mul(t_shared, G)
        RAT, RBT = ec_add(RA, T_pt), ec_add(RB, T_pt)
        eA = schnorr_challenge(RAT, PA, f"chain-A-tx-{i}")
        eB = schnorr_challenge(RBT, PB, f"chain-B-tx-{i}")

        sA_pre = (kA + eA * dA) % R
        sB_pre = (kB + eB * dB) % R
        # Party A publishes completed signature sA on chain A
        sA_pub = (sA_pre + t_shared) % R
        # Party B extracts t from (sA_pub, sA_pre) and completes chain B signature
        t_extracted = (sA_pub - sA_pre) % R
        sB_comp = (sB_pre + t_extracted) % R

        if (
            t_extracted == t_shared
            and ec_mul(sA_pub, G) == ec_add(RAT, ec_mul(eA, PA))
            and ec_mul(sB_comp, G) == ec_add(RBT, ec_mul(eB, PB))
        ):
            swap_checks += 1
        else:
            violations += 1

    out = {
        "task": "T-7983",
        "ok": violations == 0,
        "violations": violations,
        "curve": "secp256k1",
        "bip32_chains_verified": bip32_hom_checks,
        "bip32_total_hops_verified": total_hops_verified,
        "single_hop_recovery_checks": single_hop_rec_checks,
        "multihop_root_recovery_checks": multihop_rec_checks,
        "adaptor_sig_checks": adaptor_checks,
        "atomic_swap_transfer_checks": swap_checks,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7983 secp256k1 BIP-32 & Schnorr adaptor verifier: {bip32_hom_checks}/20 chains "
        f"({total_hops_verified} hops), {multihop_rec_checks}/20 multi-hop root recoveries, "
        f"{adaptor_checks}/20 adaptor checks, {swap_checks}/10 atomic swaps, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
