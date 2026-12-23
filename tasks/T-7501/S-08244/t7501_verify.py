#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7501 (randomized batch Schnorr verification).

Implements secp256k1 affine arithmetic, BIP340-style tagged-hash Schnorr
signatures with even-y key/nonce normalization, and randomized multi-scalar
batch verification:
(sum a_i s_i) P = sum a_i R_i + sum (a_i e_i) Q_i.
Tests 20 batches of 16 valid signatures and 20 batches with one forged
signature each.
"""
from __future__ import annotations

import hashlib
import json
import random
import time

P = 2 ** 256 - 2 ** 32 - 977
A = 0
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def ec_add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return x3, (lam * (x1 - x3) - y1) % P


def ec_mul(k: int, Pt):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return R


def tagged_hash(tag: bytes, msg: bytes) -> bytes:
    th = hashlib.sha256(tag).digest()
    return hashlib.sha256(th + th + msg).digest()


def x_bytes(Pt) -> bytes:
    return Pt[0].to_bytes(32, "big")


def challenge(R, Q, msg: bytes) -> int:
    return int.from_bytes(
        tagged_hash(b"BIP0340/challenge", x_bytes(R) + x_bytes(Q) + msg),
        "big",
    ) % N


def sign_key(d0: int, rng: random.Random):
    Q0 = ec_mul(d0, G)
    d = N - d0 if (Q0[1] & 1) else d0
    Q = ec_mul(d, G)
    k0 = rng.randrange(1, N)
    R0 = ec_mul(k0, G)
    k = N - k0 if (R0[1] & 1) else k0
    R = ec_mul(k, G)
    msg = rng.randbytes(32)
    e = challenge(R, Q, msg)
    s = (k + e * d) % N
    return Q, R, e, s, msg


def batch_verify(sigs, weights):
    left_scalar = 0
    rhs_R = None
    rhs_Q = None
    for (Q, R, e, s, _), a in zip(sigs, weights):
        left_scalar = (left_scalar + a * s) % N
        rhs_R = ec_add(rhs_R, ec_mul(a, R))
        rhs_Q = ec_add(rhs_Q, ec_mul(a * e % N, Q))
    left = ec_mul(left_scalar, G)
    right = ec_add(rhs_R, rhs_Q)
    return left == right


def main() -> None:
    t0 = time.time()
    rng = random.Random(0x327501)
    valid_batches = 20
    batch_size = 16
    valid_passes = 0
    corrupted_caught = 0
    signatures_generated = 0
    for bi in range(valid_batches):
        sigs = []
        for _ in range(batch_size):
            d0 = rng.randrange(1, N)
            sig = sign_key(d0, rng)
            assert sig[1][1] % 2 == 0 and sig[0][1] % 2 == 0
            assert ec_mul(sig[3], G) == ec_add(sig[1], ec_mul(sig[2], sig[0]))
            sigs.append(sig)
            signatures_generated += 1
        weights = [rng.randrange(1, N) for _ in range(batch_size)]
        assert batch_verify(sigs, weights)
        valid_passes += 1

        # Forge one signature by changing its scalar s while keeping R,Q,e.
        corrupt = list(sigs)
        j = bi % batch_size
        Qj, Rj, ej, sj, mj = corrupt[j]
        corrupt[j] = (Qj, Rj, ej, (sj + 1) % N, mj)
        weights2 = [rng.randrange(1, N) for _ in range(batch_size)]
        assert not batch_verify(corrupt, weights2)
        corrupted_caught += 1

    assert valid_passes == 20 and corrupted_caught == 20
    assert signatures_generated == 320
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "valid_batches": valid_batches,
        "valid_batch_passes": valid_passes,
        "corrupted_batches": valid_batches,
        "corrupted_batches_caught": corrupted_caught,
        "batch_size": batch_size,
        "signatures_generated": signatures_generated,
        "bip340_even_y_checked": True,
        "individual_equations_checked": True,
        "batch_equation_checked": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
