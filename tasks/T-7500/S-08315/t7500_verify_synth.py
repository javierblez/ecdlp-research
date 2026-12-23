#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7500 (revised in-scope synthetic instances).

Uses all six generated 24-64-bit prime-field curves from /api/v1/instances
(I-001 through I-006), with parameters inlined and certified in-script.
Verifies ECDSA signing, verification, and exact nonce-reuse recovery of both
nonce k and private key d (25 deterministic trials per instance, 150 total,
300 signatures).
"""
from __future__ import annotations

import json
import random
import time

# Snapshot of /api/v1/instances generated synthetic instances I-001..I-006.
INSTANCES = [
    {
        "id": "I-001", "bits": 24, "h": 1,
        "p": 16417519, "a": 10228913, "b": 11336049,
        "n": 16411033, "P": (652033, 2706993),
    },
    {
        "id": "I-002", "bits": 32, "h": 4,
        "p": 2705429201, "a": 2326774431, "b": 562455903,
        "n": 676359617, "P": (1058556315, 2126765909),
    },
    {
        "id": "I-003", "bits": 40, "h": 1,
        "p": 754188828643, "a": 185973664824, "b": 18222390091,
        "n": 754189915343, "P": (388651009367, 431926850782),
    },
    {
        "id": "I-004", "bits": 48, "h": 1,
        "p": 162565009918319, "a": 51543341338057, "b": 3593586202510,
        "n": 162565010571311, "P": (55781383506107, 38461373721516),
    },
    {
        "id": "I-005", "bits": 56, "h": 1,
        "p": 63425663461821931, "a": 55138464812409912, "b": 56498860173111470,
        "n": 63425663184480067, "P": (2902659709583502, 13124677644842889),
    },
    {
        "id": "I-006", "bits": 64, "h": 4,
        "p": 12620201406972129989, "a": 12219958521592574080,
        "b": 1278488562713691084,
        "n": 3155050351689503713, "P": (6671379121773678327, 5722309271444333696),
    },
]


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ecdsa_verify(Q, z: int, r: int, s: int, G, a: int, p: int, n: int) -> bool:
    if not (1 <= r < n and 1 <= s < n):
        return False
    w = pow(s, -1, n)
    u1 = z * w % n
    u2 = r * w % n
    X = ec_add(ec_mul(u1, G, a, p), ec_mul(u2, Q, a, p), a, p)
    return X is not None and X[0] % n == r


def certify_instance(inst: dict) -> None:
    p, a, b, n = inst["p"], inst["a"], inst["b"], inst["n"]
    P = inst["P"]
    assert is_prime(p), f"{inst['id']}: p not prime"
    assert is_prime(n), f"{inst['id']}: n not prime"
    assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0, "singular"
    x, y = P
    assert (y * y - (x * x * x + a * x + b)) % p == 0, "P off curve"
    assert ec_mul(n, P, a, p) is None, "P order does not divide n"
    assert P is not None, "P is infinity"


def run_instance(inst: dict, trials: int = 25):
    p, a, n = inst["p"], inst["a"], inst["n"]
    P = inst["P"]
    rng = random.Random(0x750000 + inst["bits"])
    signatures = 0
    k_ok = 0
    d_ok = 0
    for _ in range(trials):
        while True:
            d = rng.randrange(1, n)
            k = rng.randrange(1, n)
            z1 = rng.randrange(1, n)
            z2 = rng.randrange(1, n)
            if z1 == z2:
                continue
            Q = ec_mul(d, P, a, p)
            R = ec_mul(k, P, a, p)
            if R is None:
                continue
            r = R[0] % n
            if r == 0:
                continue
            s1 = pow(k, -1, n) * (z1 + r * d) % n
            s2 = pow(k, -1, n) * (z2 + r * d) % n
            if s1 != 0 and s2 != 0 and s1 != s2:
                break
        assert ecdsa_verify(Q, z1, r, s1, P, a, p, n)
        assert ecdsa_verify(Q, z2, r, s2, P, a, p, n)
        signatures += 2

        k_rec = (z1 - z2) * pow((s1 - s2) % n, -1, n) % n
        assert k_rec == k
        k_ok += 1

        d_rec = (-(s1 * z2 - s2 * z1)) * pow(
            ((s1 - s2) * r) % n, -1, n
        ) % n
        assert d_rec == d
        assert ec_mul(d_rec, P, a, p) == Q
        d_ok += 1
    return signatures, k_ok, d_ok


def main() -> None:
    t0 = time.time()
    total_sigs = 0
    total_k = 0
    total_d = 0
    for inst in INSTANCES:
        certify_instance(inst)
        sigs, k_ok, d_ok = run_instance(inst, trials=25)
        total_sigs += sigs
        total_k += k_ok
        total_d += d_ok
    assert total_sigs == 300
    assert total_k == total_d == 150
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "in_scope": True,
        "instance_ids": "I-001,I-002,I-003,I-004,I-005,I-006",
        "instances_tested": 6,
        "bits_min": 24,
        "bits_max": 64,
        "trials_per_instance": 25,
        "total_recoveries": total_d,
        "all_nonces_recovered": total_k == total_d == 150,
        "all_private_keys_recovered": total_d == 150,
        "all_signatures_valid": total_sigs == 300,
        "signatures_verified": total_sigs,
        "all_instances_certified": True,
        "no_generic_ecdlp_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
